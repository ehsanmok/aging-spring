import os, numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from scipy.special import gamma,gammaincc,jv
from scipy.optimize import brentq
plt.rcParams.update({'font.size':11,'axes.spines.top':False,'axes.spines.right':False})
fig,ax=plt.subplots(1,2,figsize=(11,4.3))
cols={0.5:'#2a78d6',1:'#1baf7a',2:'#eb6834',3:'#4a3aa7'}
for p,e in ((0.5,.02),(1,.01),(2,1e-4),(3,1e-5)):
    Phi=gamma(1+1/p)*(2/e)**(1/p); tf=(80/e)**(1/p)
    z=lambda t:Phi*gammaincc(1/p,e*t**p/2); om=lambda t:np.exp(-e*t**p/2)
    T=brentq(lambda t:z(t)-1,0,tf); nu=.5*(z(T)*e*p*T**(p-1)/(2*om(T))-1)
    s=solve_ivp(lambda t,y:[y[1],-np.exp(-e*t**p)*y[0]],[tf,0],[1,0],rtol=1e-10,atol=1e-13,method='DOP853',dense_output=True)
    ts=np.linspace(brentq(lambda t:z(t)-14,0,tf),brentq(lambda t:z(t)-.03,0,tf),1500); zz=np.array([z(t) for t in ts])
    ax[0].plot(zz,s.sol(ts)[0],color=cols[p],lw=2,label=f'p = {p:g}  (ν = {nu:+.3f})')
    q=np.linspace(.03,14,45); ax[0].plot(q,2**nu*gamma(1+nu)*q**-nu*jv(nu,q),'o',ms=3.2,color=cols[p])
    zs=np.logspace(1.6,-6,200); T2=[brentq(lambda t:z(t)-v,0,tf) for v in zs if v<Phi*.999]
    if p!=1:
        n=[.5*(z(t)*e*p*t**(p-1)/(2*om(t))-1) for t in T2]; ax[1].plot([-np.log(z(t)) for t in T2],n,color=cols[p],lw=2,label=f'p = {p:g}')
    else: ax[1].plot([-3.6,13.8],[0,0],color=cols[p],lw=2,label='p = 1 (fixed point)')
ax[0].set_xscale('log'); ax[0].invert_xaxis(); ax[0].set_xlabel('phase still to come, z   (time runs →)'); ax[0].set_ylabel('bounded motion x')
ax[0].set_title('Exact motion (lines) vs renormalised Bessel law (dots)',fontsize=11); ax[0].legend(frameon=False,fontsize=9,loc='lower right')
ax[1].set_xlabel('−ln z   (time runs →)'); ax[1].set_ylabel('running index ν'); ax[1].set_title('Every p flows, slowly, to the exponential spring',fontsize=11)
ax[1].axvline(0,color='#999',lw=1,ls=':'); ax[1].legend(frameon=False,fontsize=9)
plt.tight_layout(); plt.savefig(os.path.join(os.path.dirname(__file__),'..','results','renormalised_spring.png'),dpi=170)
