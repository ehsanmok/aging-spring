"""Compare the exact bounded motion of x'' + exp(-eps t^p) x = 0 with the running-index law.

Writes results/crossover_table.csv and exits with an error if a prediction misses its tolerance.
nu* is the running index at z = 1, where z is the phase still to come.
"""
import csv, os
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import gamma, gammaincc, jv

CASES = [(0.5, .2), (0.5, .05), (0.5, .02), (1, .1), (1, .01), (2, 1e-2), (2, 1e-4), (2, 1e-6),
         (3, 1e-3), (3, 1e-5), (3, 1e-7)]

def run(p, eps):
    Phi = gamma(1 + 1/p) * (2/eps)**(1/p)          # total phase
    tf = (80/eps)**(1/p)                           # stiffness e^-80 here: free flight
    z = lambda t: Phi * gammaincc(1/p, eps*t**p/2)
    om = lambda t: np.exp(-eps*t**p/2)
    T = brentq(lambda t: z(t) - 1, 0, tf)          # freeze-out
    nu = .5*(eps*p*T**(p-1)/(2*om(T)) - 1)
    s = solve_ivp(lambda t, y: [y[1], -np.exp(-eps*t**p)*y[0]], [tf, 0], [1, 0],
                  method='DOP853', rtol=1e-11, atol=1e-14, dense_output=True)
    B0, B1 = s.y[0, -1], s.y[1, -1]
    ts = np.linspace(0, tf, 200001)
    x = s.sol(ts)[0]
    i = np.where(x[1:]*x[:-1] < 0)[0][-1]
    z_last = z(brentq(lambda t: s.sol(t)[0], ts[i], ts[i+1]))
    j = brentq(lambda q: jv(nu, q), 1.0, 4.0)
    amp = np.sqrt(2*om(T)/np.pi) * 2**nu * gamma(1+nu)
    err = lambda n: (np.arctan2(B1, B0) - (Phi - np.pi/4 - np.pi*n/2) + np.pi) % (2*np.pi) - np.pi
    return dict(p=p, eps=eps, nu_star=nu, last_crossing=z_last, predicted=j,
                amplitude_error=np.hypot(B0, B1)/amp - 1, phase_error_plain=err(0),
                phase_error_with_nu=err(nu))

if __name__ == '__main__':
    out = os.path.join(os.path.dirname(__file__), '..', 'results', 'crossover_table.csv')
    rows, good = [], True
    for c in CASES:
        r = run(*c)
        nu2 = r['nu_star']**2
        # Theorem 3 says the error is O(nu*^2); 1/2 is an empirical constant for these cases.
        passed = abs(r['last_crossing'] - r['predicted']) < .5*nu2 + 1e-4
        good &= passed
        rows.append({k: f'{v:.6g}' for k, v in r.items()})
        print('PASS' if passed else 'FAIL', rows[-1], flush=True)
    with open(out, 'w', newline='') as f:
        w = csv.DictWriter(f, rows[0].keys()); w.writeheader(); w.writerows(rows)
    raise SystemExit(0 if good else 1)
