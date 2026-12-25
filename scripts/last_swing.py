"""The law of the last swing, checked four ways. Exits with an error if a check fails.

1. Exact law for theta'' + exp(-eps t) sin(theta) = 0 (Painleve III): the asymptotic data at large z
   predict the terminal spin,  sinh(pi r/4) = sqrt(exp(pi a^2/8) - 1) sin(Theta).
2. Rest law and the Pythagorean identity on Amsler's surface.
3. Universality: for other Gumbel-class aging laws, with fixed action J = 8 j w* and uniformly
   distributed initial phase, P(|v| <= x w*) -> (2/pi) arcsin(sinh(pi x/4)/sqrt(exp(2 pi j)-1)).
4. For the aging law sech t: the angle at which the pendulum comes to rest, |cos(theta/2)| -> exp(-pi j),
   and the mean of ln cosh^2(pi v/(4 w*)) -> 2 ln((1 + exp(pi j))/2).
"""
import csv, os, sys
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq
from scipy.special import loggamma

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results')

def far_data(r, sigma, Z=20000.):
    """amplitude a and phase phi of u ~ a z^-1/2 cos(z - a^2/16 ln z + phi) for u ~ r ln z + sigma."""
    s0 = np.log(1e-6)
    y = solve_ivp(lambda s, y: [y[1], -np.exp(2*s)*np.sin(y[0])], [s0, np.log(20.)], [r*s0+sigma, r],
                  rtol=1e-12, atol=1e-13, method='DOP853').y[:, -1]
    sol = solve_ivp(lambda z, y: [y[1], -y[1]/z - np.sin(y[0])], [20., Z], [y[0], y[1]/20.], rtol=1e-11,
                    atol=1e-14, method='DOP853', t_eval=np.linspace(Z-60, Z, 1200))
    z, u = sol.t, sol.y[0]
    w = (u - 2*np.pi*np.round(np.mean(u)/(2*np.pi)))*np.sqrt(z)
    a = np.max(abs(w))
    for _ in range(60):
        ph = z - a*a/16*np.log(z)
        c = np.linalg.lstsq(np.c_[np.cos(ph), -np.sin(ph)], w, rcond=None)[0]
        a = np.hypot(*c)
    return a, np.arctan2(c[1], c[0])

def theta_phase(a, phi):
    return -phi - np.pi/4 - a*a/8*np.log(2) + loggamma(1+1j*a*a/16).imag

def exact_law():
    good = True
    print("Exact law (p = 1):   r   sigma   sinh(pi r/4)   from the far field")
    for r, sigma in [(0.5, 0.3), (1.0, -1.0), (-1.5, 2.0), (2.5, 0.7), (-0.2, 1.3)]:
        a, phi = far_data(r, sigma)
        lhs = np.sinh(np.pi*r/4)
        rhs = np.sqrt(np.expm1(np.pi*a*a/8))*np.sin(theta_phase(a, phi))
        ok = abs(lhs-rhs) < 4e-3*np.exp(np.pi*a*a/16)
        good &= ok
        print(f"  {'PASS' if ok else 'FAIL'}           {r:5.2f} {sigma:6.2f}   {lhs:+.5f}       {rhs:+.5f}")
    print("Rest law |cos(theta_inf/2)| = exp(-pi j), and exp(-2 pi j1) + exp(-2 pi j2) = 1")
    for al in (0.6, 1.15, 2.0):
        j1, j2 = (far_data(0., np.pi-al)[0]**2/16, far_data(0., al)[0]**2/16)
        e1 = abs(np.exp(-np.pi*j2) - np.cos(al/2)); tot = np.exp(-2*np.pi*j1) + np.exp(-2*np.pi*j2)
        ok = e1 < 1e-3 and abs(tot-1) < 1e-3
        good &= ok
        print(f"  {'PASS' if ok else 'FAIL'}   angle {al:.2f}: exp(-pi j) = {np.exp(-np.pi*j2):.5f}, cos = {np.cos(al/2):.5f};  sum = {tot:.5f}")
    return good

LAWS = {'sech t': (lambda t: 1/np.cosh(t), 80.), 'exp(-t)': (lambda t: np.exp(-t), 80.),
        'exp(-t^2)': (lambda t: np.exp(-t*t), 9.), 'exp(-sqrt t)': (lambda t: np.exp(-np.sqrt(t)), 6000.)}

def remaining(name, Lam):
    """phase still to come z(t) and frequency w(t) for w = Lam sqrt(k0)."""
    k0, te = LAWS[name]
    om = lambda t: Lam*np.sqrt(k0(t))
    if name == 'exp(-sqrt t)':
        return (lambda t: Lam*4*np.exp(-np.sqrt(t)/2)*(np.sqrt(t)+2)), om
    return (lambda t: quad(om, t, te, epsabs=1e-12, epsrel=1e-11, limit=300)[0]), om

def shoot(name, Lam, j, ph, h=0.06):
    """terminal spins v/w*, and intercepts theta - v t, for launch phases ph and action J = 8 j w*."""
    k0, te = LAWS[name]
    zf, om = remaining(name, Lam)
    ws = om(brentq(lambda t: zf(t)-1, 0, te))
    J, w0 = 8*j*ws, om(0.)
    th, v, t = np.sqrt(2*J/w0)*np.sin(ph), np.sqrt(2*J*w0)*np.cos(ph), 0.
    f = lambda t, th: -Lam*Lam*k0(t)*np.sin(th)
    while t < te:                       # Runge-Kutta-Nystrom, step proportional to the period
        dt = min(h/(om(t)+0.02*ws), te-t)
        a1 = f(t, th); a2 = f(t+dt/2, th+dt/2*v); a3 = f(t+dt/2, th+dt/2*v+dt*dt/4*a1)
        a4 = f(t+dt, th+dt*v+dt*dt/2*a2)
        th, v, t = th+dt*v+dt*dt/6*(a1+a2+a3), v+dt/6*(a1+2*a2+2*a3+a4), t+dt
    return v/ws, th - v*t

def spins(name, Lam, j, n=1024):
    """terminal spins v/w* for n equally spaced initial phases."""
    return shoot(name, Lam, j, 2*np.pi*(np.arange(n)+.5)/n)[0]

def rest_angle(name, Lam, j):
    """angle at which the pendulum stops, for the launch phase with v = 0 (bracketing by repeated shooting)."""
    ph = np.linspace(0, 2*np.pi, 129)
    for _ in range(5):
        v, x = shoot(name, Lam, j, ph)
        i = np.where(v[1:]*v[:-1] <= 0)[0][0]      # v is a continuous function of the phase
        lo, hi = ph[i], ph[i+1]
        ph = np.linspace(lo, hi, 33)
    return x[i] + (x[i+1]-x[i])*v[i]/(v[i]-v[i+1])

def quantile_error(v, j):
    """largest gap between observed and predicted quantiles of |v|/w*, relative to the maximal spin."""
    n = len(v)
    q = (np.arange(n)+.5)/n
    amp = np.sqrt(np.expm1(2*np.pi*j))
    law = 4/np.pi*np.arcsinh(amp*np.sin(np.pi*q/2))
    return np.max(abs(np.sort(abs(v))-law))/(4/np.pi*np.arcsinh(amp))

def nu_star(name, Lam):
    """running index at freeze-out, 2 nu = -1 - z w'/w^2 at z = 1."""
    k0, te = LAWS[name]
    zf, om = remaining(name, Lam)
    t = brentq(lambda t: zf(t)-1, 0, te); h = 1e-5*(1+t)
    return .5*(-1 - (om(t+h)-om(t-h))/(2*h)/om(t)**2)

def universality():
    good, rows = True, []
    print("Universality: quantile error, relative to the maximal spin, and divided by the index nu*")
    for name, Lams in [('sech t', (30, 300)), ('exp(-t)', (30, 300)), ('exp(-t^2)', (30, 1000)),
                       ('exp(-sqrt t)', (3, 100))]:
        for j in (0.05, 0.3, 1.0):
            errs, nus = [], []
            for L in Lams:
                v = spins(name, L, j); errs.append(quantile_error(v, j)); nus.append(nu_star(name, L))
                rows.append({'law': name, 'Lambda': L, 'j': j, 'nu_star': f'{nus[-1]:+.4f}',
                             'quantile_error': f'{errs[-1]:.4f}'})
            if name in ('sech t', 'exp(-t)'):
                ok, note = errs[-1] < .02 and errs[-1] < errs[0], ''
            else:                       # first correction is linear in nu*, which decays like 1/ln(Lambda)
                rat = [e/abs(x) for e, x in zip(errs, nus)]
                ok = errs[-1] < errs[0] and rat[-1] < 2
                note = '  error/|nu*| = ' + ', '.join(f'{x:.2f}' for x in rat)
            good &= ok
            print(f"  {'PASS' if ok else 'FAIL'}  {name:13s} j={j:.2f}  " +
                  ' -> '.join(f'{e:.4f}' for e in errs) + note, flush=True)
    with open(os.path.join(OUT, 'last_swing_law.csv'), 'w', newline='') as fh:
        w = csv.DictWriter(fh, rows[0].keys()); w.writeheader(); w.writerows(rows)
    return good

def other_laws(name='sech t', Lam=300):
    good = True
    print(f"Rest angle and mean for the aging law {name}, Lambda = {Lam}")
    for j in (0.05, 0.3, 1.0):
        c, want = abs(np.cos(rest_angle(name, Lam, j)/2)), np.exp(-np.pi*j)
        m, mwant = np.mean(np.log(np.cosh(np.pi*spins(name, Lam, j, 256)/4)**2)), 2*np.log((1+np.exp(np.pi*j))/2)
        ok = abs(c-want) < 1e-3 and abs(m-mwant) < 1e-2*mwant
        good &= ok
        print(f"  {'PASS' if ok else 'FAIL'}  j={j:.2f}  |cos(theta/2)| = {c:.5f}, exp(-pi j) = {want:.5f};  mean {m:.4f}, predicted {mwant:.4f}", flush=True)
    return good

if __name__ == '__main__':
    g = exact_law() & other_laws() & universality()
    print("ALL PASS" if g else "SOME FAILED"); sys.exit(0 if g else 1)
