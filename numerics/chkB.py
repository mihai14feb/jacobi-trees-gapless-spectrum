# Lemma 4: Green functions at E_j as c->0 against i*kappa*h_x(zeta0), zeta0 = minimiser of Theta; Lemma 2: N_G = N_H + 1 - T.
import numpy as np
from scipy.optimize import minimize
from solve import G
import good_f as gf
for nm in ('W3','W4','W5','W7','K32+e','2K3'):
    n,cy,ch=gf.fam[nm]; g=G(n,cy+ch); out=[]; mg=[]
    for j in range(1,n):
        th=np.pi*j/n; x=np.arange(n); om=-np.exp(2j*th*x); h=lambda z: np.abs(om-z)**2/(1-abs(z)**2)
        def Th(p):
            z=p[0]+1j*p[1]
            if abs(z)>=1: return 1e9
            H=h(z); return sum(H[a]*H[b] for a,b in ch)
        q=minimize(Th,[.01,.02],method='Nelder-Mead',options=dict(xatol=1e-12,fatol=1e-14,maxiter=4000)); z0=q.x[0]+1j*q.x[1]; H=h(z0); pred=1j*H/(2*np.sin(th))
        e=[]
        for c in (1e-3,1e-4):
            w2=np.r_[np.ones(n),c*np.ones(len(ch))]; Ej=-2*np.cos(th); m=g.m(np.zeros(n),w2,[Ej],1e-11); W=np.r_[w2,w2]; Gx=1/(-(Ej+1e-11j)-(m*W)@g.A.T)[0]; e.append(np.abs(Gx/pred-1).max())
        out.append(e); mg.append(abs(z0))
    out=np.array(out); print(nm,'|zeta0| max %.3f'%max(mg),'max rel. error of G_x at c=1e-3, 1e-4:',['%.1e'%v for v in out.max(0)],flush=True)
# Lemma 2 on K4 + vertex joined to two vertices
K4=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]; H=G(4,K4); g=G(5,K4+[(0,4),(1,4)]); E=-1.45; e2=.01
top=lambda gr,D,w2,E: None
def N(gr,D,w2,E,cuts):   # N = n - int_E^top, Gauss-Legendre pieces
    x,wt=np.polynomial.legendre.leggauss(40); s=0; pts=[E]+[c for c in cuts if c>E]+[3.4]
    for a,b in zip(pts,pts[1:]): s+=(b-a)/2*np.dot(wt,gr.dens(np.array(D,float),np.array(w2,float),(a+b)/2+(b-a)/2*x,1e-10).sum(1))
    return gr.n-s
for Dv in (-1.5,-1.55):
    Q=e2/(E-Dv); u=(np.polynomial.legendre.leggauss(30)); q=Q/2*(u[0]+1); val=0
    for qq,ww in zip(q,u[1]):
        mm=g.m(np.r_[np.zeros(4),E-e2/qq],np.r_[np.ones(6),e2,e2],[E],1e-11)[0]; S=mm[6+g.M]+mm[7+g.M]; val+=Q/2*ww*S.imag/abs(1+qq*S)**2/np.pi
    cuts=np.r_[E+np.array([.005,.02,.05,.1,.2,.4]),np.linspace(-.8,2.8,14),2.8284,2.829,2.83,2.835,2.84,2.86,2.9]
    print('Lemma 2: N_G %.5f'%N(g,[0,0,0,0,Dv],[1]*6+[e2,e2],E,cuts),'N_H+1-T %.5f'%(N(H,[0]*4,[1]*6,E,cuts)+1-val),'T %.4f'%val,flush=True)
