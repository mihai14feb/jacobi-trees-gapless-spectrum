# Direction "yes": Hamiltonian cycle with weight 1, D=0, chords with small weight^2=c. Expect positive density at all interior energies.
import numpy as np,sys
from solve import G
fam={}
for k in (3,4,5,7): # wheel: hub 0, rim 1..k ; Hamiltonian cycle 0,1,...,k
    fam['W%d'%k]=(k+1,[(i,(i+1)%(k+1)) for i in range(k+1)],[(0,i) for i in range(2,k)]+[(1,k)])
fam['K32+e']=(5,[(i,(i+1)%5) for i in range(5)],[(0,2),(1,4)])
fam['2K3']=(3,[(0,1),(1,2),(2,0)],[(0,1),(1,2),(2,0)])
fam['K33 (bipartite)']=(6,[(i,(i+1)%6) for i in range(6)],[(0,3),(1,4),(2,5)])
fam['theta C5+chord (G-h forest)']=(5,[(i,(i+1)%5) for i in range(5)],[(0,2)])
