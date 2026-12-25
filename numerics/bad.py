# Direction "no": G-h a forest. For random coefficients check that a gap touches every eigenvalue of G-h (so all n-1 gaps are open).
import numpy as np
from solve import G
fam={'triangle(2,2,1)':(3,[(0,1),(0,1),(0,2),(0,2),(1,2)]),'path3+hub':(4,[(1,2),(2,3),(0,1),(0,1),(0,2),(0,3),(0,3)]),'star3+hub':(5,[(1,2),(1,3),(1,4),(0,2),(0,2),(0,3),(0,3),(0,4),(0,4)]),'two trees':(5,[(1,2),(3,4),(0,1),(0,1),(0,2),(0,2),(0,3),(0,3),(0,4),(0,4)])}
s=np.r_[10.**-np.arange(1,6.1,.25)]
for nm,(n,ed) in fam.items():
    g=G(n,ed); r=np.random.default_rng(5); ok=0; tot=0; worst=[]; dl=0
    for t in range(40):
        D=r.normal(size=n)*r.choice([.1,.5,1.5]); w=np.exp(r.normal(size=len(ed))*.5)
        T=np.diag(D[1:]); 
        for (a,b),x in zip(ed,w):
            if a and b: T[a-1,b-1]+=x; T[b-1,a-1]+=x
        for lam in np.linalg.eigvalsh(T):
            E=np.r_[lam-s,lam+s]; d=g.dens(D,w**2,E,1e-10).sum(1); q=d<1e-3; tot+=1; hit=q.any(); ok+=hit
            width=np.r_[s,s][q].max() if hit else 0; worst.append(width)
    print(nm,'eigenvalues of G-h with a gap touching them:',ok,'/',tot,' smallest one-sided gap seen',sorted(worst)[:5],flush=True)
