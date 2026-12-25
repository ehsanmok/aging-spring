"""Chaos by repair. Exits with an error if a check fails.

1. A repaired aging pendulum whose net turns between repairs spell the first digits of pi.
2. Springs repaired at random times: positive Lyapunov exponent, except for the ageless spring.
3. Springs repaired rarely are always unstable: |trace| > 2 for long service intervals.
"""
import csv, os, sys
import numpy as np
from scipy.integrate import solve_ivp

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results')
DIGITS = [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3, 2, 3, 8, 4, 6, 2, 6, 4, 3]

def segment(th, v, tau, dense=False):
    """one service interval of theta'' + exp(-t) sin(theta) = 0 with its derivative in (theta, v)."""
    k = lambda t: np.exp(-t)
    f = lambda t, y: [y[1], -k(t)*np.sin(y[0]), y[3], -k(t)*np.cos(y[0])*y[2], y[5], -k(t)*np.cos(y[0])*y[4]]
    return solve_ivp(f, [0, tau], [th, v, 1, 0, 0, 1], rtol=1e-12, atol=1e-13, method='DOP853', dense_output=dense)

def spell(digits, tau):
    """states at the repairs of an orbit, released from rest, that makes digits[i] net turns in interval i."""
    n = len(digits)+1
    y = segment(np.pi, 0., tau).y[:, -1]; a, b = y[3], y[5]
    vt = np.array([2*np.pi*m/tau for m in digits]+[0.])
    v = np.r_[0., vt[:-1]]; x = np.r_[(vt[:-1]-b*v[:-1])/a, 0.]
    for it in range(60):
        J, F, r = np.zeros((2*n, 2*n)), np.zeros(2*n), 0
        F[0] = v[0]; J[0, n] = 1; r = 1
        for i, m in enumerate(digits):
            y = segment(np.pi+x[i], v[i], tau).y[:, -1]
            F[r] = y[0]-(np.pi+x[i+1]+2*np.pi*m); J[r, i], J[r, n+i], J[r, i+1] = y[2], y[4], -1; r += 1
            F[r] = y[1]-v[i+1]; J[r, i], J[r, n+i], J[r, n+i+1] = y[3], y[5], -1; r += 1
        F[r] = x[-1]; J[r, n-1] = 1
        d = np.linalg.solve(J, -F); st = min(1, .5/np.max(abs(d))); x += st*d[:n]; v += st*d[n:]
        if np.max(abs(d)) < 1e-11: break
    return x, v

def propagators(p, eps, tmax, h=0.01):
    """table of fundamental matrices of x'' + exp(-eps t^p) x = 0 from 0 to t (p=None: k = 1)."""
    n = int(tmax/h)+1; M = np.zeros((n+1, 2, 2)); m = np.eye(2); M[0] = m
    k = (lambda t: 1.) if p is None else (lambda t: np.exp(-eps*t**p))
    A = lambda t: np.array([[0, 1.], [-k(t), 0]])
    for i in range(n):
        t = i*h; a, b, c = A(t), A(t+h/2), A(t+h)
        K1 = a@m; K2 = b@(m+h/2*K1); K3 = b@(m+h/2*K2); K4 = c@(m+h*K3)
        m = m+h/6*(K1+2*K2+2*K3+K4); M[i+1] = m
    return M

def lyapunov(M, draw, rng, walkers=4000, steps=4000, h=0.01):
    ang = rng.uniform(0, 2*np.pi, walkers); x, v = np.cos(ang), np.sin(ang); tot = np.zeros(walkers)
    for s in range(steps):
        m = M[np.minimum((draw(walkers)/h+.5).astype(int), len(M)-1)]
        X, V = m[:, 0, 0]*x+m[:, 0, 1]*v, m[:, 1, 0]*x+m[:, 1, 1]*v
        r = np.hypot(X, V); x, v = X/r, V/r
        if s >= 200: tot += np.log(r)
    tot /= steps-200
    return tot.mean(), tot.std()/np.sqrt(walkers)

if __name__ == '__main__':
    good, rows = True, []
    tau = 60.
    x, v = spell(DIGITS, tau)
    turns = [(segment(np.pi+x[i], v[i], tau).y[0, -1]-np.pi-x[i])/(2*np.pi) for i in range(len(DIGITS))]
    got = [int(round(t)) for t in turns]
    ok = got == DIGITS; good &= ok
    print('PASS' if ok else 'FAIL', 'turns between repairs:', ''.join(map(str, got)))
    rng = np.random.default_rng(1)
    for name, p, eps in [('ageless k = 1', None, 0), ('exp(-0.1 sqrt t)', .5, .1), ('exp(-0.1 t)', 1, .1),
                         ('exp(-0.01 t^2)', 2, .01), ('exp(-0.001 t^3)', 3, .001)]:
        M = propagators(p, eps, 600. if p == 1 else 240.)
        lam, err = lyapunov(M, lambda n: rng.exponential(5., n), rng)
        ok = abs(lam) < 4*err+1e-6 if p is None else lam > 8*err
        good &= ok
        rows.append({'spring': name, 'repairs': 'Poisson, mean 5', 'lyapunov_per_repair': f'{lam:.5f}', 'std_error': f'{err:.5f}'})
        print('PASS' if ok else 'FAIL', f'{name:18s} repaired at random: Lyapunov exponent per repair {lam:+.5f} +- {err:.5f}', flush=True)
        if p is not None:
            a = 300 if p == 1 else 120
            tr = abs(np.trace(M[int(a/.01):], axis1=1, axis2=2))
            ok = tr.min() > 2 if p > .5 else True
            good &= ok
            if p > .5: print('PASS' if ok else 'FAIL', f'{name:18s} repaired every T, {a} < T < {2*a}: smallest |trace| {tr.min():.2f} > 2')
    with open(os.path.join(OUT, 'random_repairs.csv'), 'w', newline='') as fh:
        w = csv.DictWriter(fh, rows[0].keys()); w.writeheader(); w.writerows(rows)
    print("ALL PASS" if good else "SOME FAILED"); sys.exit(0 if good else 1)
