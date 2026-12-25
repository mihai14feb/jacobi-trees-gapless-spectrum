# Supergraph lemma in the regime eps^2 << delta^2 << c^2: H=K_{3,2}+e, add leaves with levels just above label energies of H.
import numpy as np,sys
from solve import G
import good_f as gf
n,cy,ch=gf.fam['K32+e']; b=.1; w5=np.r_[np.ones(5),b,b]; g5=G(5,cy+ch)
def lab(j):
    E=np.linspace(-3,3,2401); d=g5.dens(np.zeros(5),w5,E,1e-7).sum(1); return np.interp(j,np.cumsum(d)*(E[1]-E[0]),E+(E[1]-E[0])/2)
extra=int(sys.argv[1]); dl=.004; e2=1e-8; lv=[lab(j)+dl for j in (2,1,3)[:extra]]
ed=cy+ch+[(h,5+i) for i in range(extra) for h in (0,1,3)]; g=G(5+extra,ed)
D=np.r_[np.zeros(5),lv]; w2=np.r_[w5,[e2]*(3*extra)]
E=[np.linspace(-2.15,2.15,1200)]
for L in lv: E+= [L+np.linspace(-1,1,201)*k for k in (.02,.002,3e-5,1e-6,1e-7)]
E=np.unique(np.concatenate(E)); d=np.concatenate([g.dens(D,w2,x,1e-10).sum(1) for x in np.array_split(E,8)]); i=d.argmin()
print('K_{3,%d}+e: n=%d levels'%(2+extra,5+extra),np.round(lv,4),'min density on [-2.15,2.15]: %.4f at %.5f; mass %.3f'%(d[i],E[i],np.trapezoid(d,E)),flush=True)
