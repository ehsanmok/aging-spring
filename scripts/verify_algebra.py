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
print("ALL PASS" if allok else "SOME FAILED")
raise SystemExit(0 if allok else 1)
