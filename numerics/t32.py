import numpy as np, mpmath as mp
from solve import G
n,ed=5,[(1,2),(1,3),(1,4),(0,2),(0,2),(0,3),(0,3),(0,4),(0,4)]; g=G(n,ed); r=np.random.default_rng(5)
for t in range(33):
    D=r.normal(size=n)*r.choice([.1,.5,1.5]); w=np.exp(r.normal(size=len(ed))*.5)
mp.mp.dps=40; T=mp.matrix(4,4)
for i in range(4): T[i,i]=mp.mpf(D[i+1])
for (a,b),x in zip(ed,w):
    if a and b: T[a-1,b-1]+=mp.mpf(x); T[b-1,a-1]+=mp.mpf(x)
ev,V=mp.eigsy(T); lam=ev[2]; phi=np.array([float(V[i,2]) for i in range(4)])
D0=np.array([float(mp.mpf(x)-lam) for x in D]); c=np.array([w[i]*phi[ed[i][1]-1] for i in range(3,9)])
print('lambda',mp.nstr(lam,10),'D_h-lambda %.4f'%D0[0],'port couplings c',c.round(4),' 2max c^2 < sum c^2:',2*(c**2).max()<(c**2).sum(), (2*(c**2).max()/(c**2).sum()).round(4))
s=10.**-np.arange(1,15,1.)
def side(t,eta=1e-17):
    Dt=D0.copy(); Dt[0]=t; E=np.r_[-s,s]; d=g.dens(Dt,w**2,E,eta).sum(1); return d[:len(s)],d[len(s):]
for t in (D0[0],D0[0]+.3,D0[0]-.3,D0[0]+1,D0[0]-1,D0[0]+3,D0[0]-3):
    b,a=side(t); z=lambda d: ['%.0e'%x for x,y in zip(s,d) if y<1e-3][:1]
    print('t=%.3f'%t,'gap below reaches',z(b) or 'none','| gap above reaches',z(a) or 'none')
b,a=side(D0[0]); print('original: below',b.round(3).tolist()); print('          above',a.round(3).tolist())
