# Section 2.7: near lambda (D_h>t_c) G_h ~ eta*k0 and G_x ~ -phi(x)^2/(eta*k0*M), k0=(M(D_h-t_c))^(-1/2)
import numpy as np
src=open('chkA.py').read().split("e1=[];idn=[]")[0].rsplit('for nm',1)[0]; exec(src)
r=np.random.default_rng(5)
for nm,(n,ed) in fams.items():
    g=G(n,ed); eh=[];ex=[]
    for t in range(10):
        D=r.normal(size=n)*.5; w=np.exp(r.normal(size=len(ed))*.3)
        for i in range(n-1):
            P,lam,c,K=data(D,w,ed,i)
            if 2*(c**2).max()>.95*(c**2).sum(): continue
            M,a=alpha(c); tc=tcrit(lam,c,K,M,a); Dt=D-lam; Dt[0]=tc-lam+1.; k0=M**-.5
            T=np.diag(Dt[1:]).astype(float)
            for (u,v),x in zip(ed,w):
                if u: T[u-1,v-1]+=x; T[v-1,u-1]+=x
            ev,V=np.linalg.eigh(T); ph=V[:,np.abs(ev).argmin()]; row=[]; rx=[]
            for e in (1e-6,1e-8):
                m=g.m(Dt,w**2,[e],1e-6*e**1.5)[0]; q=np.sqrt(e); W=w**2; s=m[:g.M]*W; row.append(abs(1/(Dt[0]-e-sum(s[p] for p in P))/(q*k0)-1))
                U=np.zeros(n-1,complex)
                for p in P: U[ed[p][1]-1]+=W[p]*m[p+g.M]
                rx.append(np.abs(np.diag(np.linalg.inv(T-e*np.eye(n-1)-np.diag(U)))/(-ph**2/(q*k0*M))-1).max())
            eh.append(row); ex.append(rx)
    print(nm,len(eh),'G_h median',np.median(eh,0).round(5),'G_x median',np.median(ex,0).round(5),flush=True)
