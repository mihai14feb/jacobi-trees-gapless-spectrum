# Physical half-tree functions by Newton continuation in eta; density of states on the universal cover.
import numpy as np
class G:
    def __init__(s,n,ed):
        s.n,s.ed,M=n,ed,len(ed); s.M=M
        s.tail=np.array([a for a,b in ed]+[b for a,b in ed]); s.head=np.array([b for a,b in ed]+[a for a,b in ed]); rev=np.r_[np.arange(M)+M,np.arange(M)]
        s.B=(s.tail[None,:]==s.head[:,None]).astype(float); s.B[np.arange(2*M),rev]=0      # B[g,g']=1 if g' leaves head(g), g' != rev g
        s.A=np.zeros((n,2*M)); s.A[s.tail,np.arange(2*M)]=1
    def m(s,D,w2,E,eta_end=1e-9):
        E=np.asarray(E,float); W=np.r_[w2,w2]; BW=s.B*W[None,:]; I=np.eye(2*s.M); d=D[s.head]
        eta=2.; m=np.full((len(E),2*s.M),.5j)
        while True:
            z=E+1j*eta
            for it in range(60):
                S=m@BW.T; F=1/(d-z[:,None]-S); r=F-m
                if it>1 and np.abs(r).max()<1e-12*(1+np.abs(m).max()): break
                J=I[None]-(F**2)[:,:,None]*BW[None]
                st=np.linalg.solve(J,r[:,:,None])[:,:,0]; new=m+st
                bad=(new.imag<=0).any(1); new[bad]=.5*m[bad]+.5*F[bad]; m=new
            if eta<=eta_end: break
            eta=max(eta*.6,eta_end)
        s.res=np.abs(r).max(1)/(1+np.abs(m).max(1)); return m
    def dens(s,D,w2,E,eta_end=1e-9):
        m=s.m(D,w2,E,eta_end); W=np.r_[w2,w2]; z=np.asarray(E)+1j*eta_end
        return (1/(D[None,:]-z[:,None]-(m*W)@s.A.T)).imag/np.pi
