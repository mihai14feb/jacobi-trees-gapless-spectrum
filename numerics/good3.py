import numpy as np,sys
from solve import G
import good_f as gf
def scan(nm,n,ed,D,w2,pts,R,k=1600,eta=1e-8):
    g=G(n,ed); E=np.unique(np.r_[np.linspace(-R,R,k),pts]); d=np.concatenate([g.dens(np.array(D,float),np.array(w2,float),e,eta).sum(1) for e in np.array_split(E,8)])
    on=np.flatnonzero(d>1e-4); h=np.flatnonzero(np.diff(on)>1); N=np.trapezoid(d,E)
    print(nm,'| hull [%.3f,%.3f]'%(E[on[0]],E[on[-1]]),'holes:',[(round(E[on[i]],5),round(E[on[i+1]],5)) for i in h][:6],'min dens inside %.4f'%d[on[0]+2:on[-1]-2].min(),'mass %.3f/%d'%(N,n),flush=True)
f=lambda c0,s,k=161: c0+np.linspace(-s,s,k)
K4=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]; job=sys.argv[1]
def E1of(n,ed,w2,lab):
    g=G(n,ed); E=np.linspace(-3,3,1501); d=g.dens(np.zeros(n),np.array(w2,float),E,1e-7).sum(1); N=np.cumsum(d)*(E[1]-E[0]); return E[np.searchsorted(N,lab)]
if job=='a':
    ed=[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3)]
    scan('dumbbell, equal bands (labels collide)',6,ed,[0]*6,[1.03,1,.97,1,1.02,.98,.003],np.r_[f(-1,.05),f(1,.05)],2.6)
if job in 'bc':
    E1=E1of(4,K4,[1]*6,1); dl,e2={'b':(.1,3e-4),'c':(.02,3e-2)}[job]
    scan('K4 + pendant vertex, delta=%g eps2=%g (E_1=%.4f)'%(dl,e2,E1),5,K4+[(0,4)],[0,0,0,0,E1+dl],[1]*6+[e2],np.r_[f(E1+dl,40*e2),f(E1+dl,3*e2),f(E1+dl,.05)],3.2)
if job in 'de':
    n,cy,ch=gf.fam['K32+e']; b=.05; E1=E1of(5,cy+ch,[1]*5+[b,b],2)
    if job=='d': scan('K33+e from K32+e',6,cy+ch+[(0,5),(1,5),(3,5)],[0]*5+[E1+.1],[1]*5+[b,b]+[2e-4]*3,np.r_[f(E1+.1,.01),f(E1+.1,.1),f(E1,.05)],2.6)
    else: scan('K34+e',7,cy+ch+[(0,5),(1,5),(3,5),(0,6),(1,6),(3,6)],[0]*5+[E1+.1,E1+.16],[1]*5+[b,b]+[2e-4]*3+[1e-4]*3,np.r_[f(E1+.1,.01),f(E1+.16,.01),f(E1+.1,.1),f(E1,.05)],2.6)
