# Exact (symbolic / rational) checks of every algebraic step in the no-closed-form proof.
import sympy as sp, itertools
from fractions import Fraction as Fr
ok=lambda n,c: (print(("PASS " if c else "FAIL ")+n), c)[1]
allok=True
r,b,u=sp.symbols('r b u')
# 1. Kovacic recursion from conjugate Riccati solutions, and discriminant log-derivative
for N in (1,2,3,4,5):
    w=sp.symbols('w1:%d'%(N+1)); D=lambda f: sum(sp.diff(f,x)*(r-x**2) for x in w)
    es=[sp.Integer(1)]+[(-1)**j*sum(sp.prod(c) for c in itertools.combinations(w,j)) for j in range(1,N+1)]+[sp.Integer(0)]
    e=lambda j: es[j] if j<=N+1 else 0
    c=all(sp.expand((j+2)*e(j+2)-(e(1)*e(j+1)-D(e(j+1))-r*(N-j)*e(j)))==0 for j in range(N))
    allok&=ok(f"recursion, degree N={N}",c)
    if N>=2:
        g=sp.prod(w[i]-w[j] for i in range(N) for j in range(N) if i!=j)
        allok&=ok(f"D(disc) = 2(N-1) e1 disc, N={N}", sp.expand(D(g)-2*(N-1)*es[1]*g)==0)
# 2. residue step: with rho>0 the leading coefficients never vanish
c=all(all(q>0 for q in __import__('itertools').accumulate(range(N+1),lambda q,j:q*(rho+j)/(j+1),initial=Fr(1)))
      for N in range(1,40) for rho in (Fr(1,7),Fr(3,2),Fr(5)))
allok&=ok("finite-point residues strictly positive",c)
# 3. behaviour at u = infinity: positivity recursion, and forced value beta = (N/2) b
c=True
for N in range(2,60):
    q,x,y=Fr(1),Fr(1),Fr(0); k=0
    while True:
        if 2*k+1==N+1: c&= (x>0 and y>0 and y/x==Fr(N,2)); break
        q=Fr(N-2*k,2*k+2)*q
        if 2*k+2==N+1: c&= q>0; break
        x,y=(q+(N-2*k-1)*x)/(2*k+3),((2*k+2)*q+(N-2*k-1)*y)/(2*k+3); k+=1
allok&=ok("infinity: contradiction for every N=2..59; beta/b = N/2",c)
# 4. rational case: w = S'/S + A reduces to (star)
t=sp.symbols('t'); S,A,U=[sp.Function(n)(t) for n in 'SAU']
w=S.diff(t)/S+A
allok&=ok("w=S'/S+A  <=>  (star)", sp.simplify((w.diff(t)+w**2+U**2)*S-(S.diff(t,2)+2*A*S.diff(t)+(A.diff(t)+A**2+U**2)*S))==0)
# 5. exact renormalised equation  x_ss + 2 nu x_s + z^2 x = 0
om,z,x=[sp.Function(n)(t) for n in ('om','z','x')]
th=lambda f: -(z/om)*f.diff(t)
two_nu=th(om/z)/(om/z)
allok&=ok("renormalised equation", sp.simplify((om/z)**2*(th(th(x))+two_nu*th(x)+z**2*x)-(x.diff(t,2)+om**2*x))==0)
# 6. exact flow for k = exp(-eps t^p)
p,ep=sp.symbols('p epsilon',positive=True); T=sp.symbols('t',positive=True); Z=sp.Function('Z')(T)
phi=ep*T**p; O=sp.exp(-phi/2); f1=phi.diff(T); eta=phi.diff(T,2)/f1**2; a=Z*f1/(2*O)
ds=lambda f: sp.simplify((-(Z/O)*f.diff(T)).subs(Z.diff(T),-O))
allok&=ok("flow a_s = a(1-a-2a eta)", sp.simplify(ds(a)-a*(1-a-2*a*eta))==0)
allok&=ok("flow eta_s = (2p/(p-1)) a eta^2", sp.simplify(ds(eta)-2*p/(p-1)*a*eta**2)==0)
allok&=ok("2 nu = a - 1", sp.simplify(ds(O/Z)/(O/Z)-(a-1))==0)
# 7. solvable partner
e=sp.symbols('e',positive=True); X=sp.cos(2/e*sp.exp(-e*T/2))
allok&=ok("damping eps/2 exactly solvable", sp.simplify(X.diff(T,2)+e/2*X.diff(T)+sp.exp(-e*T)*X)==0)
# 8. power laws are fixed points with constant index nu=1/(alpha-2)
al=sp.symbols('alpha',positive=True); y=sp.symbols('y',positive=True)
om_=y**(-al/2); z_=y**(1-al/2)/(al/2-1)
nu_=sp.simplify((-(z_/om_)*sp.diff(sp.log(om_/z_),y))/2)
allok&=ok("power law index = 1/(alpha-2)", sp.simplify(nu_-1/(al-2))==0)
# 9. the renormalised equation for an arbitrary force f, with l = z/om and 2 nu = l'
fo=sp.Function('f')(t); l_=z/om; nu2=l_.diff(t).subs(z.diff(t),-om)
xs=lambda f: -l_*f.diff(t)
lhs=(x.diff(t,2)+om**2*fo)*l_**2; rhs=(xs(xs(x))+nu2*xs(x)+z**2*fo)
allok&=ok("x_ss + 2 nu x_s + z^2 f(x) for any force", sp.simplify((lhs-rhs).doit().subs(z.diff(t),-om))==0)
# 10. Painleve obstruction: l^2 (ln k)'' = 4 (nu_s + nu (1+2 nu))
n_=sp.simplify(l_.diff(t).subs(z.diff(t),-om)/2); ns=sp.simplify((-l_*n_.diff(t)).subs(z.diff(t),-om))
allok&=ok("Painleve obstruction identity", sp.simplify(l_**2*(2*sp.log(om)).diff(t,2)-4*(ns+n_*(1+2*n_)))==0)
# 11. movable logarithm: W = k e^{i theta} = -4 T^-2 (1 + c T^2 + (kap/3) T^2 ln T) solves (ln W)'' = kap - W/2 + k^2/(2W) to the order T^0
Tt,cc,kap,k2=sp.symbols('T c kappa k2',positive=True); de=cc*Tt**2+kap/3*Tt**2*sp.log(Tt)
W=-4/Tt**2*(1+de); res=sp.expand((sp.log(-W)).diff(Tt,2)-kap+W/2-k2/(2*W))
allok&=ok("movable logarithm has coefficient (ln k)''/3", sp.limit(sp.simplify(res),Tt,0,'+')==0)
# 12. algebra of the law of the last swing: D^2 = cosh^2 y - cos^2 c, and the average over the phase
y_,c_=sp.symbols('y c',real=True)
allok&=ok("|sin(iy-c)|^2 = sinh^2 y + sin^2 c = cosh^2 y - cos^2 c",
  sp.simplify(sp.expand(sp.cosh(y_)**2*sp.sin(c_)**2+sp.sinh(y_)**2*sp.cos(c_)**2-(sp.sinh(y_)**2+sp.sin(c_)**2)).rewrite(sp.exp))==0 and
  sp.simplify((sp.sinh(y_)**2+sp.sin(c_)**2-(sp.cosh(y_)**2-sp.cos(c_)**2)).rewrite(sp.exp))==0)
import mpmath as mp
mp.mp.dps=25
c=all(abs(mp.quad(lambda q: mp.log(1+K*mp.sin(q)**2),[0,mp.pi/2,mp.pi])/mp.pi-2*mp.log((1+mp.sqrt(1+K))/2))<1e-15 for K in (.3,5,400))
allok&=ok("mean of ln(1+K sin^2) = 2 ln((1+sqrt(1+K))/2)",c)
# 13. sine-Gordon: psi(2 sqrt(x y)) satisfies psi_xy = psi'' + psi'/z
X_,Y_=sp.symbols('X Y',positive=True); zz=sp.symbols('zeta',positive=True); P=sp.Function('P')
ex=P(2*sp.sqrt(X_*Y_)).diff(X_,Y_).doit(); tgt=(P(zz).diff(zz,2)+P(zz).diff(zz)/zz)
F=lambda f: sp.simplify(ex.subs(P,sp.Lambda(zz,f)).doit()-tgt.subs(P,sp.Lambda(zz,f)).doit().subs(zz,2*sp.sqrt(X_*Y_)))
allok&=ok("psi_xy = psi'' + psi'/z", all(F(f)==0 for f in (zz**2,zz**5,sp.exp(zz),sp.sin(zz))))
# 14. two different stiffnesses generate sl(2): [E,F]=H from A(k)=E-kF
E_,F_=sp.Matrix([[0,1],[0,0]]),sp.Matrix([[0,0],[1,0]])
allok&=ok("[E,F] = H", E_*F_-F_*E_==sp.diag(1,-1))
# 15. surface of revolution with curvature exp(-r): cone angle 2 pi J0(2)
sol=mp.odefun(lambda r,y:[y[1],-mp.e**(-r)*y[0]],0,[0,1]); 
allok&=ok("slope at infinity for K = exp(-r) is J0(2)", abs(sol(45)[1]-mp.besselj(0,2))<1e-12)
print("ALL PASS" if allok else "SOME FAILED")
raise SystemExit(0 if allok else 1)
