"""Draws the four figures of the paper into paper/figures."""
import os, sys
import logging
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq
from scipy.special import gamma, jv, loggamma
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
logging.getLogger('fontTools').setLevel(logging.ERROR)
import last_swing as LS, chaos as CH

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
BLUE, ORANGE, AQUA, INK, INK2, GRID, AXIS = '#257de0', '#f47230', '#00b894', '#191919', '#666666', '#e7e7e7', '#c2c2c2'
plt.rcParams.update({'font.family': 'STIXGeneral', 'mathtext.fontset': 'stix', 'font.size': 9.5, 'axes.titlesize': 10,
                     'axes.spines.top': False, 'axes.spines.right': False, 'axes.edgecolor': AXIS, 'xtick.color': INK2,
                     'ytick.color': INK2, 'axes.labelcolor': INK, 'text.color': INK, 'axes.titlelocation': 'left',
                     'lines.linewidth': 1.6, 'pdf.fonttype': 42, 'legend.frameon': False})

def save(fig, name):
    fig.savefig(os.path.join(ROOT, 'paper', 'figures', name+'.pdf'), bbox_inches='tight', pad_inches=.03,
                metadata={'CreationDate': None, 'ModDate': None})
    plt.close(fig); print('drew', name, flush=True)

# ---------------------------------------------------------------- Figure 1: three ways to die
def tail(k0, end):
    return lambda t: quad(lambda s: np.sqrt(k0(s)), t, end, epsabs=1e-13, epsrel=1e-11, limit=300)[0]

def three_classes():
    fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.75), gridspec_kw={'wspace': .3})
    zs = np.linspace(.02, 12.5, 700)
    cases = [(-2/3, ORANGE, 'Weibull', lambda t: np.maximum(1-t, 0)*(1+3*t*t), None, 1., 3e3),
             (0., BLUE, 'Gumbel', lambda t: 1/np.cosh(t), None, 60., 300.),
             (1., AQUA, 'Fréchet', lambda t: (1+t*t)**-2., lambda t: np.arctan2(1, t), 1e6, 300.)]
    for xi, c, name, k0, z0, end, Lam in cases:
        nu = xi/2
        ax[0].plot(zs, 2**nu*gamma(1+nu)*zs**-nu*jv(nu, zs), color=c)
        z0 = z0 or tail(k0, end)
        Z = lambda t: Lam*z0(t)
        far = brentq(lambda t: Z(t)-1e-3, 0, end); T = brentq(lambda t: Z(t)-1, 0, far); near = brentq(lambda t: Z(t)-12.6, 0, T)
        sol = solve_ivp(lambda s, y: [y[1]*np.exp(s), -Lam**2*k0(np.expm1(s))*y[0]*np.exp(s)], [np.log1p(far), np.log1p(near)],
                        [1, 0], rtol=1e-10, atol=1e-13, dense_output=True, method='DOP853')
        zz = np.linspace(.3, 12.3, 34)
        tt = [brentq(lambda t: Z(t)-q, near, far) for q in zz]
        ax[0].plot(zz, [sol.sol(np.log1p(t))[0] for t in tt], 'o', ms=3, mfc='white', mec=c, mew=1)
    ax[0].axhline(0, color=AXIS, lw=.8, zorder=0); ax[0].invert_xaxis()
    ax[0].set_xlabel('phase still to come, $z$   (time runs to the right)'); ax[0].set_ylabel('motion that comes to rest')
    ax[0].set_title('(a) The last swing in each class'); ax[0].set_ylim(-.8, 1.72); ax[0].set_yticks([-.5, 0, .5, 1])
    for y, (n, c) in zip((.965, .885, .805), (('Fréchet, $\\xi=1$', AQUA), ('Gumbel, $\\xi=0$', BLUE), ('Weibull, $\\xi=-2/3$', ORANGE))):
        ax[0].plot([.05, .115], [y, y], color=c, transform=ax[0].transAxes); ax[0].text(.14, y, n, transform=ax[0].transAxes, va='center', fontsize=8)
    # (b) running index
    def index(k0, z0, tlo, thi, Lam=1., n=160, log=False):
        ts = np.geomspace(tlo, thi, n) if log else np.linspace(tlo, thi, n)
        om = lambda t: np.sqrt(k0(t)); out = []
        for t in ts:
            h = 1e-5*(1+t) if thi > 1 else 1e-6
            z = z0(t); dw = (om(t+h)-om(t-h))/(2*h); out.append((-np.log(z), -1-z*dw/om(t)**2))
        return np.array(out).T
    L = [('$e^{-\\sqrt{t}}$', BLUE, index(lambda t: np.exp(-np.sqrt(t)), lambda t: 4*np.exp(-np.sqrt(t)/2)*(np.sqrt(t)+2), 6., 900., log=True), (0, 6)),
         ('$e^{-t^2}$', BLUE, index(lambda t: np.exp(-t*t), tail(lambda t: np.exp(-t*t), 12.), .25, 5.3), (0, -11)),
         ('$(1+t^2)^{-2}$', AQUA, index(lambda t: (1+t*t)**-2., lambda t: np.arctan2(1, t), .3, 2e4, log=True), (0, 5)),
         ('$(1-t)(1+3t^2)$', ORANGE, index(lambda t: np.maximum(1-t, 0)*(1+3*t*t), tail(lambda t: np.maximum(1-t, 0)*(1+3*t*t), 1.), .02, .997), (0, 5))]
    for y in (1, 0, -2/3): ax[1].axhline(y, color=AXIS, lw=.8, ls=(0, (3, 2)), zorder=0)
    for name, c, (s, v), off in L:
        m = s < 9.6; ax[1].plot(s[m], v[m], color=c)
    ax[1].set_xlim(-1.2, 9.8); ax[1].set_ylim(-1.15, 1.45)
    ax[1].text(6.3, 1.08, '$(1+t^2)^{-2}$', fontsize=8.5); ax[1].text(6.3, .21, '$e^{-\\sqrt{t}}$', fontsize=8.5)
    ax[1].text(3.0, -.37, '$e^{-t^2}$', fontsize=8.5); ax[1].text(4.6, -.97, '$(1-t)(1+3t^2)$', fontsize=8.5)
    ax[1].set_yticks([1, 0, -2/3]); ax[1].set_yticklabels(['$1$', '$0$', '$-2/3$'])
    ax[1].set_xlabel('$-\\ln z$   (time runs to the right)'); ax[1].set_ylabel('running index $2\\nu$')
    ax[1].set_title('(b) The index runs to its class')
    save(fig, 'three_classes')

# ---------------------------------------------------------------- Figure 2: the law of the last swing
def law():
    fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.85), gridspec_kw={'wspace': .28})
    js = [(1., ORANGE), (.3, BLUE), (.05, AQUA)]
    Lam, n = 300, 1024
    z0 = 2*Lam
    ph0 = 2*np.pi*(np.arange(n)+.5)/n
    tt = np.linspace(-np.pi, np.pi, 500)
    for j, c in js:
        amp = np.sqrt(np.expm1(2*np.pi*j))
        ax[0].plot(tt, -4/np.pi*np.arcsinh(amp*np.sin(tt)), color=c)
        v = LS.spins('exp(-t)', Lam, j, n=n)
        # phase predicted from the launch, no fitted constant
        Th = ph0-3*np.pi/4+z0-j*np.log(z0)-2*j*np.log(2)+loggamma(1+1j*j).imag
        Th = (Th+np.pi) % (2*np.pi)-np.pi
        k = np.arange(8, n, 32); ax[0].plot(Th[k], v[k], 'o', ms=3, mfc='white', mec=c, mew=1)
        q = np.linspace(0, 1, 400); xs = 4/np.pi*np.arcsinh(amp*np.sin(np.pi*q/2))
        ax[1].plot(xs, q, color=c)
        for name, mk in (('sech t', 'o'), ('exp(-t^2)', 's')):
            w = np.sort(abs(LS.spins(name, 300 if name == 'sech t' else 1000, j, n=n))); k = np.arange(18, n, 60 if mk == 'o' else 66)
            ax[1].plot(w[k], (k+.5)/n, mk, ms=3.1, mfc='white' if mk == 'o' else c, mec=c, mew=1)
    ax[0].axhline(0, color=AXIS, lw=.8, zorder=0)
    ax[0].set_xticks([-np.pi, 0, np.pi]); ax[0].set_xticklabels(['$-\\pi$', '$0$', '$\\pi$'])
    ax[0].set_xlabel('phase $\\Theta$'); ax[0].set_ylabel('terminal spin $v_\\infty/\\omega_*$')
    ax[0].set_title('(a) Exponential aging: exact law')
    for y, l in ((-4.35, '$j=1$'), (-1.5, '$j=0.3$'), (.32, '$j=0.05$')): ax[0].text(np.pi/2, y, l, ha='center', fontsize=9)
    ax[0].set_ylim(-5.2, 5.2)
    ax[1].set_xlabel('$x$'); ax[1].set_ylabel('$P(|v_\\infty|\\leq x\\,\\omega_*)$'); ax[1].set_xlim(0, 5.2); ax[1].set_ylim(0, 1.03)
    ax[1].set_title('(b) Universal distribution of the spin')
    ax[1].text(.86, .93, '$j=0.05$', fontsize=9); ax[1].text(2.02, .62, '$j=0.3$', fontsize=9); ax[1].text(3.62, .55, '$j=1$', fontsize=9)
    ax[1].plot([.78], [.17], 'o', ms=3.6, mfc='white', mec=INK2, transform=ax[1].transAxes); ax[1].text(.81, .17, 'sech $t$', transform=ax[1].transAxes, va='center', fontsize=8)
    ax[1].plot([.78], [.08], 's', ms=3.6, color=INK2, transform=ax[1].transAxes); ax[1].text(.81, .08, '$e^{-t^2}$', transform=ax[1].transAxes, va='center', fontsize=8)
    save(fig, 'last_swing')

# ---------------------------------------------------------------- Figure 3: Amsler's surface
def amsler_surface(al=1.15, L=3.3, n=181, zm=26.):
    """points R[i, j] of Amsler's surface at asymptotic coordinates (X[i], X[j]), and psi as a function of x*y."""
    f = lambda s, y: [y[1], (np.sin(y[0])-y[1])/s]
    e = 1e-6; y0 = lambda s: [al+np.sin(al)*s, np.sin(al)*(1+.5*np.cos(al)*s)]
    top = max(L*L, zm*zm/4)+1
    P = solve_ivp(f, [e, top], y0(e), rtol=1e-10, atol=1e-12, dense_output=True, method='DOP853').sol
    M = solve_ivp(f, [-e, -top], y0(-e), rtol=1e-10, atol=1e-12, dense_output=True, method='DOP853').sol
    at = lambda s, i: P(s)[i] if s > e else (M(s)[i] if s < -e else (al, np.sin(al))[i])
    X = np.linspace(-L, L, n); i0 = n//2; R = np.zeros((n, n, 3))
    b, N0 = np.array([1., 0, 0]), np.array([0, 0, 1.]); c0 = np.cross(N0, b)
    for jy, y in enumerate(X):       # the line x = 0 is straight; the other asymptotic lines have torsion -1, curvature -psi_x
        N = np.cos(y)*N0-np.sin(y)*c0; a = np.cos(al)*b-np.sin(al)*np.cross(N, b); c = np.cross(N, a)
        def rhs(x, u):
            a, c, N = u[3:6], u[6:9], u[9:12]; kg = -at(x*y, 1)*y
            return np.concatenate([a, kg*c, -kg*a-N, c])
        u0 = np.concatenate([b*y, a, c, N])
        for sg in (1, -1):
            xs = X[i0:] if sg > 0 else X[:i0+1][::-1]
            s = solve_ivp(rhs, [0, xs[-1]], u0, t_eval=xs, rtol=1e-7, atol=1e-9, method='DOP853')
            R[i0+sg*np.arange(len(xs)), jy] = s.y[:3].T
    return X, R, i0, at

def draw_surface(ax, X, R, i0, pos='#84b9f3', neg='#f9b48f', line=INK, lw=1.8, zoom=1.28):
    XX, YY = np.meshgrid(X, X, indexing='ij'); S = XX*YY
    # rotate so that both lines are visible, shade by the normal
    du, dv = np.gradient(R, axis=0), np.gradient(R, axis=1); nn = np.cross(du, dv); nn /= np.linalg.norm(nn, axis=2, keepdims=True)+1e-12
    lt = np.array([.35, -.5, .79]); sh = .45+.55*abs(nn@lt)
    rgb = matplotlib.colors.to_rgb
    col = np.clip(np.where(S[..., None] > 0, np.array(rgb(pos)), np.array(rgb(neg)))*sh[..., None], 0, 1)
    Rm = R.copy(); Rm[abs(S) > 6.4] = np.nan
    ax.plot_surface(Rm[..., 0], Rm[..., 1], Rm[..., 2], facecolors=col, rstride=1, cstride=1, linewidth=0, antialiased=False, shade=False, rasterized=True)
    for q in (R[i0], R[:, i0]): ax.plot(q[:, 0], q[:, 1], q[:, 2], color=line, lw=lw, zorder=10)
    ax.set_axis_off(); ax.view_init(elev=62, azim=-52); ax.set_box_aspect((1, 1, .9), zoom=zoom)
    lim = 2.75; ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_zlim(-lim*.9, lim*.9)

def amsler():
    al, zm = 1.15, 26.
    X, R, i0, at = amsler_surface(al, zm=zm)
    fig = plt.figure(figsize=(6.6, 3.05))
    ax = fig.add_axes([-.02, -.14, .55, 1.1], projection='3d')
    draw_surface(ax, X, R, i0)
    a2 = fig.add_axes([.61, .16, .38, .70])
    z = np.linspace(1e-2, zm, 1500)
    p1 = np.pi-np.array([at(q*q/4, 0) for q in z]); p2 = np.array([at(-q*q/4, 0) for q in z])
    a2.axhline(0, color=AXIS, lw=.8, zorder=0)
    a2.plot(z, p1, color=BLUE); a2.plot(z, p2, color=ORANGE); a2.invert_xaxis()
    a2.set_xlabel('$z=2\\sqrt{|xy|}$   (time runs to the right)'); a2.set_ylabel('pendulum angle')
    a2.text(9.2, 1.62, 'quadrants $xy>0$', fontsize=8.5, ha='right'); a2.plot([21.5, 19.6], [1.68, 1.68], color=BLUE); a2.text(9.2, 1.32, 'quadrants $xy<0$', fontsize=8.5, ha='right'); a2.plot([21.5, 19.6], [1.38, 1.38], color=ORANGE)
    a2.set_yticks([0, al, np.pi-al]); a2.set_yticklabels(['$0$', '$\\alpha$', '$\\pi-\\alpha$'])
    a2.set_title('(b) The two pendulums on it')
    fig.text(.0, .895, "(a) Amsler's surface, $K=-1$", fontsize=10)
    save(fig, 'amsler')

# ---------------------------------------------------------------- Figure 4: chaos by repair
def chaos():
    tau = 60.; x, v = CH.spell(CH.DIGITS, tau); m = 12
    fig = plt.figure(figsize=(6.6, 4.7)); gs = fig.add_gridspec(2, 3, height_ratios=[1, 1.15], hspace=.52, wspace=.3)
    ax = fig.add_subplot(gs[0, :]); tot = 0.
    for i in range(m):
        s = segment = CH.segment(np.pi+x[i], v[i], tau, dense=True); t = np.linspace(0, tau, 400)
        ax.plot(i+t/tau, tot+(s.sol(t)[0]-np.pi)/(2*np.pi), color=BLUE)
        ax.axvline(i, color=GRID, lw=.8, zorder=0)
        d = (s.y[0, -1]-np.pi-x[i+1])/(2*np.pi)
        ax.text(i+.5, tot+d+3.2, str(CH.DIGITS[i]), ha='center', fontsize=10)
        tot += d
    ax.set_xlim(0, m); ax.set_ylim(-1, tot+6); ax.set_xticks(range(0, m+1, 2)); ax.set_xlabel('repairs'); ax.set_ylabel('net turns made')
    ax.set_title('(a) A repaired pendulum whose turns between repairs spell $\\pi$')
    def step(th, v, tau, n):
        h = tau/n
        for i in range(n):
            t = i*h; k1, k2, k3 = np.exp(-t), np.exp(-t-h/2), np.exp(-t-h)
            a1 = -k1*np.sin(th); a2 = -k2*np.sin(th+h/2*v); a3 = -k2*np.sin(th+h/2*v+h*h/4*a1); a4 = -k3*np.sin(th+h*v+h*h/2*a2)
            th, v = th+h*v+h*h/6*(a1+a2+a3), v+h/6*(a1+2*a2+2*a3+a4)
        return th, v
    for q, (tau, lab) in enumerate(((1.5, '(b) often, $\\tau=1.5$'), (4., '(c) $\\tau=4$'), (8., '(d) rarely, $\\tau=8$'))):
        a = fig.add_subplot(gs[1, q])
        th = np.r_[np.linspace(-np.pi, np.pi, 46), np.full(44, .01), np.full(44, np.pi-.01)]; w = np.r_[np.zeros(46), np.linspace(-2.9, 2.9, 88)]
        P = []
        for i in range(420):
            th, w = step(th, w, tau, max(30, int(26*tau))); P.append(np.c_[(th+np.pi) % (2*np.pi)-np.pi, w])
        P = np.concatenate(P); a.plot(P[:, 0], P[:, 1], ',', color=INK, alpha=.55, rasterized=True)
        a.set_xlim(-np.pi, np.pi); a.set_ylim(-2.9, 2.9); a.set_xticks([-np.pi, 0, np.pi]); a.set_xticklabels(['$-\\pi$', '$0$', '$\\pi$'])
        a.set_title(lab); a.set_xlabel('$\\theta$ at a repair')
        if q == 0: a.set_ylabel("$\\theta'$ at a repair")
        else: a.set_yticklabels([])
    save(fig, 'chaos')

if __name__ == '__main__':
    todo = sys.argv[1:] or ['three_classes', 'law', 'amsler', 'chaos']
    for name in todo: globals()[name]()
