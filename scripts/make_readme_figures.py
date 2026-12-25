"""Draws the figures of the README into docs/img, each for light and dark mode."""
import os, sys
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import gamma, jv, loggamma
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import last_swing as LS, chaos as CH, make_figures as MF

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'docs', 'img')
THEMES = {
    'light': dict(bg='#ffffff', ink='#191919', ink2='#666666', axis='#c2c2c2', grid='#e7e7e7', mid='#c9c9c9',
                  blue='#257de0', orange='#f47230', aqua='#00b894', pos='#84b9f3', neg='#f9b48f'),
    'dark': dict(bg='#0d1117', ink='#efefef', ink2='#a5a5a5', axis='#4a5059', grid='#262c36', mid='#565c66',
                 blue='#338ced', orange='#e76624', aqua='#00a888', pos='#4f97e6', neg='#e58a5b')}
DPI = 200

def style(c):
    plt.rcParams.update({'font.family': 'STIXGeneral', 'mathtext.fontset': 'stix', 'font.size': 15, 'axes.spines.top': False,
                         'axes.spines.right': False, 'axes.edgecolor': c['axis'], 'xtick.color': c['ink2'], 'ytick.color': c['ink2'],
                         'axes.labelcolor': c['ink'], 'text.color': c['ink'], 'figure.facecolor': c['bg'], 'axes.facecolor': c['bg'],
                         'savefig.facecolor': c['bg'], 'lines.linewidth': 2.4})

def save(fig, name, theme):
    fig.savefig(os.path.join(OUT, f'{name}-{theme}.png'), dpi=DPI)
    plt.close(fig); print('drew', name, theme, flush=True)

# ------------------------------------------------ one pendulum, many launch phases
def fan_data(Lam=20., j=.3, n=60, t1=17.5):
    J, w0 = 8*j*.5, Lam                                     # w* = 1/2 for the aging law exp(-t)
    f = lambda t, y: [y[1], -Lam**2*np.exp(-t)*np.sin(y[0])]
    def run(ph):
        s = solve_ivp(f, [0, 60], [np.sqrt(2*J/w0)*np.sin(ph), np.sqrt(2*J*w0)*np.cos(ph)], rtol=1e-9, atol=1e-10,
                      dense_output=True, method='DOP853')
        return s
    t = np.linspace(2.2, t1, 1500)
    ph = 2*np.pi*(np.arange(n)+.5)/n
    S = [run(p) for p in ph]
    v = np.array([s.y[1, -1] for s in S])
    rest = []
    for i in range(n):
        if v[i]*v[(i+1) % n] < 0:
            p = brentq(lambda p: run(p).y[1, -1], ph[i], ph[i]+2*np.pi/n, xtol=1e-12)
            rest.append(run(p).sol(t)[0])
    return t, [s.sol(t)[0] for s in S], v, rest, 2*np.log(2*Lam)

def hero(theme, c, data):
    t, X, v, rest, ts = data
    fig = plt.figure(figsize=(8, 4.1)); ax = fig.add_axes([0, 0, 1, 1])
    cm = LinearSegmentedColormap.from_list('spin', [c['orange'], c['mid'], c['blue']])
    for x, w in sorted(zip(X, v), key=lambda q: abs(q[1])):
        ax.plot(t, x, color=cm(.5+.5*w/np.max(abs(v))), lw=1.15, alpha=.85, solid_capstyle='round')
    for x in rest: ax.plot(t, x, color=c['ink'], lw=2.3, zorder=5, solid_capstyle='round')
    ax.set_xlim(2.2, 17.5); ax.set_ylim(-9.4, 9.4); ax.set_axis_off()
    kw = dict(fontsize=17, ha='center', color=c['ink'])
    ax.text(4.2, 2.6, 'it swings', **kw); ax.text(ts+.15, 4.6, 'the last swing', **kw); ax.text(11.9, -8.3, 'free flight', **kw)
    save(fig, 'hero', theme)

# ------------------------------------------------ A: three ways to die
def classes(theme, c, data=None):
    fig, ax = plt.subplots(figsize=(8, 4.1)); fig.subplots_adjust(left=.035, right=.965, top=.97, bottom=.17)
    zs = np.linspace(1e-3, 12.4, 900)
    ax.axhline(0, color=c['axis'], lw=1, zorder=0)
    for xi, col, y, lab in ((1., c['aqua'], 1.62, 'power-law aging, $\\xi=1$: last zero at $\\pi$'),
                            (0., c['blue'], 1.38, 'exponential aging, $\\xi=0$: last zero at $2.40$'),
                            (-2/3, c['orange'], 1.14, 'finite life, $\\xi=-2/3$: last zero at $1.87$')):
        nu = xi/2; ax.plot(zs, 2**nu*gamma(1+nu)*zs**-nu*jv(nu, zs), color=col)
        ax.plot([brentq(lambda q: jv(nu, q), 1.2, 3.5)], [0], 'o', ms=10, color=col, mec=c['bg'], mew=1.8, zorder=6)
        ax.plot([12.3, 11.6], [y, y], color=col, lw=3); ax.text(11.35, y, lab, va='center', fontsize=15)
    ax.invert_xaxis(); ax.set_ylim(-.8, 1.75); ax.set_yticks([]); ax.spines['left'].set_visible(False)
    ax.set_xticks([12, 9, 6, 3, 0]); ax.set_xlabel('phase still to come (radians), time runs to the right')
    save(fig, 'classes', theme)

# ------------------------------------------------ B: the law of the last swing
def law_data(Lam=300, n=1024):
    ph0, z0, out = 2*np.pi*(np.arange(n)+.5)/n, 2*Lam, []
    for j in (1., .3, .05):
        Th = ph0-3*np.pi/4+z0-j*np.log(z0)-2*j*np.log(2)+loggamma(1+1j*j).imag
        out.append((j, (Th+np.pi) % (2*np.pi)-np.pi, LS.spins('exp(-t)', Lam, j, n=n)))
    return out

def law(theme, c, data):
    fig, ax = plt.subplots(figsize=(8, 4.1)); fig.subplots_adjust(left=.115, right=.975, top=.96, bottom=.17)
    tt = np.linspace(-np.pi, np.pi, 700); ax.axhline(0, color=c['axis'], lw=1, zorder=0)
    for (j, Th, v), col in zip(data, (c['orange'], c['blue'], c['aqua'])):
        ax.plot(tt, -4/np.pi*np.arcsinh(np.sqrt(np.expm1(2*np.pi*j))*np.sin(tt)), color=col)
        k = np.arange(8, len(v), 32); ax.plot(Th[k], v[k], 'o', ms=6.5, mfc=c['bg'], mec=col, mew=1.7)
    for y, l in ((4.15, 'action $j=1$'), (1.32, '$j=0.3$'), (-.62, '$j=0.05$')): ax.text(-np.pi/2, y, l, ha='center', va='center', fontsize=15)
    ax.set_xticks([-np.pi, 0, np.pi]); ax.set_xticklabels(['$-\\pi$', '$0$', '$\\pi$']); ax.set_yticks([-4, 0, 4]); ax.set_ylim(-5.3, 5.3)
    ax.set_xlabel('phase $\\Theta$, computed from the launch'); ax.set_ylabel('terminal spin  $v_\\infty/\\omega_*$')
    save(fig, 'law', theme)

# ------------------------------------------------ C: Amsler's surface
def surface(theme, c, data):
    X, R, i0, at = data
    fig = plt.figure(figsize=(6, 5)); ax = fig.add_axes([0, 0, 1, 1], projection='3d')
    ax.patch.set_alpha(0)
    MF.draw_surface(ax, X, R, i0, c['pos'], c['neg'], c['ink'] if theme == 'light' else '#ffffff', 2.4, zoom=1.42)
    save(fig, 'surface', theme)

# ------------------------------------------------ E: chaos by repair
def pi_data(tau=60., m=12):
    x, v = CH.spell(CH.DIGITS, tau); out, tot = [], 0.
    for i in range(m):
        s = CH.segment(np.pi+x[i], v[i], tau, dense=True); t = np.linspace(0, tau, 300)
        d = (s.y[0, -1]-np.pi-x[i+1])/(2*np.pi)
        out.append((i+t/tau, tot+(s.sol(t)[0]-np.pi)/(2*np.pi), tot, d)); tot += d
    return out, tot

def pi_turns(theme, c, data):
    seg, tot = data
    fig, ax = plt.subplots(figsize=(8, 4.1)); fig.subplots_adjust(left=.09, right=.97, top=.98, bottom=.17)
    for i, (t, y, y0, d) in enumerate(seg):
        ax.axvline(i, color=c['grid'], lw=1.2, zorder=0); ax.plot(t, y, color=c['blue'], lw=2.8, solid_capstyle='round')
        ax.text(i+.42, y0+d+2.6, str(CH.DIGITS[i]), ha='center', fontsize=21)
    ax.set_xlim(0, len(seg)); ax.set_ylim(-1, tot+8); ax.set_xticks(range(0, len(seg)+1, 2)); ax.set_yticks([0, 20, 40])
    ax.set_xlabel('repairs'); ax.set_ylabel('net turns made')
    save(fig, 'pi', theme)

if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True)
    jobs = {'hero': (hero, fan_data), 'classes': (classes, lambda: None), 'law': (law, law_data),
            'surface': (surface, lambda: MF.amsler_surface(n=361)), 'pi': (pi_turns, pi_data)}
    for name in sys.argv[1:] or jobs:
        draw, compute = jobs[name]; data = compute()
        for theme, c in THEMES.items(): style(c); draw(theme, c, data)
