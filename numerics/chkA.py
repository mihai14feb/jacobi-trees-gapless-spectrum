# Part (A), case 2: scaled solution A_gamma/eta -> k*alpha with k^2 = B/(A (D_h-t_c)); solvability identity; explicit example; case 1.
import numpy as np
from scipy.optimize import brentq
from solve import G
def data(D,w,ed,idx):
    P=[i for i,(a,b) in enumerate(ed) if a==0]; T=np.diag(D[1:]).astype(float)
    for (a,b),x in zip(ed,w):
        if a: T[a-1,b-1]+=x; T[b-1,a-1]+=x
    ev,V=np.linalg.eigh(T); lam=ev[idx]; v=[ed[i][1]-1 for i in P]; W=np.array([w[i] for i in P]); c=W*V[v,idx]
    R=sum(np.outer(V[:,m],V[:,m])/(ev[m]-lam) for m in range(len(ev)) if m!=idx); K=W[:,None]*W[None,:]*R[np.ix_(v,v)]
    return P,lam,c,K
def alpha(c):
    c2=c**2; k=len(c); q=c2.argmax(); f=lambda M,s: sum((s if i==q else 1)*np.sqrt(max(0,1-4*c2[i]/M)) for i in range(k))-(k-2)
    M0=4*c2[q]; s=1 if f(M0,1)<=0 else -1; hi=2*M0
    while f(hi,s)*f(M0,s)>0: hi*=2
    M=brentq(f,M0,hi,args=(s,),xtol=1e-14); sq=np.sqrt(np.maximum(0,1-4*c2/M)); sq[q]*=s; return M,M/(2*c2)*(1-sq)
def tcrit(lam,c,K,M,y): return lam+np.trace(K)-((K-np.diag(np.diag(K)))*np.outer(c*y,c*y)).sum()/M
fams={'triangle(2,2,1)':(3,[(0,1),(0,1),(0,2),(0,2),(1,2)]),'star3+hub':(5,[(1,2),(1,3),(1,4),(0,2),(0,2),(0,3),(0,3),(0,4),(0,4)]),'path3+hub':(4,[(1,2),(2,3),(0,1),(0,1),(0,2),(0,3),(0,3)])}
r=np.random.default_rng(3)
for nm,(n,ed) in fams.items():
    g=G(n,ed); e1=[];idn=[];lead=[]
    for t in range(12):
        D=r.normal(size=n)*.5; w=np.exp(r.normal(size=len(ed))*.3)
        for i in range(n-1):
            P,lam,c,K=data(D,w,ed,i); c2=c**2
            if 2*c2.max()>.97*c2.sum(): continue
            M,a=alpha(c); B,A=1.,M; sig=(c2*a).sum()-c2*a; beta=c2/sig; lead.append(np.abs(1/a-(beta.sum()-beta)).max()); tc=tcrit(lam,c,K,M,a)
            # solvability identity l.g(k alpha) = A(t_c-D_h)+B/k^2
            k=1.7; aa=k*a; s=(c2*aa).sum()-c2*aa; m=len(c); X=np.zeros(m)
            for x in range(m):
                o=[y for y in range(m) if y!=x]; kk=sum(K[x,y]*aa[y]*c[y] for y in o); q=1+sum(c[u]*aa[u]*K[u,v]*aa[v]*c[v] for u in o for v in o); X[x]=K[x,x]-2*c[x]*kk/s[x]+c2[x]*q/s[x]**2
            gg=X.sum()-X-(D[0]-lam); idn.append(abs((c2*a*gg).sum()-(A*(tc-D[0])+B/k**2)))
            Dt=D-lam; Dt[0]=tc-lam+1.0; k0=np.sqrt(B/A)          # D_h = t_c+1, energies measured from lambda
            row=[]
            for e in (1e-6,1e-8): mm=g.m(Dt,w**2,[e],1e-6*e**1.5)[0]; row.append(np.abs(mm[[p+g.M for p in P]]/np.sqrt(e)/(k0*a)-1).max())
            e1.append(row)
    e1=np.array(e1); print(nm,'cases',len(e1),'leading eq %.0e'%max(lead),'solvability identity %.0e'%max(idn),'rel.err of A/(eta k alpha) at e=1e-6,1e-8: median',np.median(e1,0).round(5),'max',e1.max(0).round(4),flush=True)
# explicit example: triangle with two doubled edges, D=0, w=1
n,ed=fams['triangle(2,2,1)']; g=G(n,ed)
for i in (0,1): P,lam,c,K=data(np.zeros(3),np.ones(5),ed,i); M,a=alpha(c); print('example lambda',lam,'M',M,'alpha',a.round(6),'t_c',tcrit(lam,c,K,M,a))
E=np.linspace(-3.6,3.6,7201); d=g.dens(np.zeros(3),np.ones(5),E,1e-9).sum(1); on=d>1e-3; idx=np.flatnonzero(np.diff(on.astype(int))); print('band edges near',E[idx].round(3).tolist())
# case 1: dominant port -> lambda inside a gap with N=i for every D_h
bad=0;tot=0
for nm,(n,ed) in fams.items():
    g=G(n,ed)
    for t in range(15):
        D=r.normal(size=n)*.5; w=np.exp(r.normal(size=len(ed))*.3); w[[i for i,(a,b) in enumerate(ed) if a==0][0]]*=6
        for i in range(n-1):
            P,lam,c,K=data(D,w,ed,i)
            if 2*(c**2).max()>1.1*(c**2).sum(): tot+=1; bad+=g.dens(D,w**2,[lam],1e-12).sum()>1e-6
print('case 1 checked',tot,'violations',bad)
