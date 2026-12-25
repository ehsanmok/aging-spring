"""Three ways to die: the last crossing of x'' + Lam^2 k0(t) x = 0 tends to z = j_{xi/2,1}, where xi is the
extreme-value index of the aging law and z is the phase still to come. Exits with an error on failure."""
import csv, os, sys
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq
from scipy.special import jv

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results')
first_zero = lambda nu: brentq(lambda q: jv(nu, q), max(1e-3, 1.2+1.2*nu), 4.2+1.6*nu)

def last_crossing(k0, z0, end, Lam):
    """phase still to come at the last zero of the motion that arrives with zero velocity."""
    Z = lambda t: Lam*z0(t)
    lo, hi = 0., end
    far = brentq(lambda t: Z(t)-1e-5, lo, hi); T = brentq(lambda t: Z(t)-1, lo, far)
    near = brentq(lambda t: Z(t)-6, lo, T)
    q = lambda t: np.log1p(t)
    f = lambda s, y: [y[1]*np.exp(s), -Lam*Lam*k0(np.expm1(s))*y[0]*np.exp(s)]
    sol = solve_ivp(f, [q(far), q(near)], [1, 0], rtol=1e-11, atol=1e-30 if end > 1 else 1e-13, dense_output=True, method='DOP853')
    ss = np.linspace(q(far), q(near), 20000); x = sol.sol(ss)[0]
    i = np.where(x[1:]*x[:-1] < 0)[0][0]
    return Z(np.expm1(brentq(lambda s: sol.sol(s)[0], ss[i+1], ss[i])))

def tail(k0, end):
    return lambda t: quad(lambda s: np.sqrt(k0(s)), t, end, epsabs=1e-13, epsrel=1e-12, limit=400)[0]

def cubic_tail(t):
    c = max(10*t, 10.)
    return quad(lambda u: 1/np.sqrt(1+u**3), t, c, epsabs=1e-14, epsrel=1e-12, limit=400)[0] + \
        quad(lambda w: 2/np.sqrt(1+w**6), 0, 1/np.sqrt(c), epsabs=1e-15, epsrel=1e-12)[0]

CASES = [  # name, class, xi, k0, z0, end, Lambdas, tolerance at the largest Lambda
    ('sech t', 'Gumbel', 0, lambda t: 1/np.cosh(t), None, 60., (1e1, 1e3), 1e-4),
    ('exp(-t^2)', 'Gumbel', 0, lambda t: np.exp(-t*t), None, 9., (1e2, 1e4, 1e6), 4e-2),
    ('exp(-exp t)', 'Gumbel', 0, lambda t: np.exp(-np.exp(t)), None, 4.2, (1e2, 1e4, 1e6), 7e-2),
    ('(1+t^2)^-2', 'Frechet', 1, lambda t: (1+t*t)**-2., lambda t: np.arctan2(1, t), 1e13, (1e1, 1e2, 1e4), 1e-4),
    ('(1+t^3)^-1', 'Frechet', 2, lambda t: 1/(1+t**3), cubic_tail, 1e22, (1e1, 1e2), 1e-4),
    ('1-t', 'Weibull', -2/3, lambda t: np.maximum(1-t, 0.), lambda t: 2/3*(1-t)**1.5, 1., (1e2, 1e4), 1e-4),
    ('(1-t)(1+3t^2)', 'Weibull', -2/3, lambda t: np.maximum(1-t, 0.)*(1+3*t*t), 'q1', 1., (1e2, 1e4), 1e-3)]

if __name__ == '__main__':
    good, rows = True, []
    for name, cls, xi, k0, z0, end, Lams, tol in CASES:
        if z0 is None or z0 == 'q1': z0 = tail(k0, end)
        want = first_zero(xi/2)
        got = [last_crossing(k0, z0, end, L) for L in Lams]
        ok = abs(got[-1]-want) < tol
        good &= ok
        print(f"{'PASS' if ok else 'FAIL'}  {name:14s} {cls:8s} xi={xi:+.2f}  " + ' -> '.join(f'{x:.5f}' for x in got) +
              f"   predicted {want:.5f}", flush=True)
        rows += [{'law': name, 'class': cls, 'xi': f'{xi:+.3f}', 'Lambda': f'{L:g}', 'last_crossing': f'{x:.5f}',
                  'predicted': f'{want:.5f}'} for L, x in zip(Lams, got)]
    with open(os.path.join(OUT, 'three_classes.csv'), 'w', newline='') as fh:
        w = csv.DictWriter(fh, rows[0].keys()); w.writeheader(); w.writerows(rows)
    print("ALL PASS" if good else "SOME FAILED"); sys.exit(0 if good else 1)
