# Every connected nonbipartite loopless multigraph with min degree >=3 must have one of: a vertex h with G-h a forest; two disjoint cycles; a subgraph W_k, K_{3,2}+e, or doubled triangle.
import itertools,sys
import networkx as nx
n,mx=int(sys.argv[1]),int(sys.argv[2]); prs=list(itertools.combinations(range(n),2))
def cyc(m,S):  # does G[S] contain a cycle
    S=list(S); e=sum(m[p] for p in itertools.combinations(S,2)); H=nx.Graph(); H.add_nodes_from(S); H.add_edges_from(p for p in itertools.combinations(S,2) if m[p]); return e>len(S)-nx.number_connected_components(H)
def mk(k,E):
    m={}
    for a,b in E: p=(min(a,b),max(a,b)); m[p]=m.get(p,0)+1
    return k,m
T=[mk(3,[(0,1),(0,1),(1,2),(1,2),(0,2),(0,2)]),mk(5,[(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(3,4)])]  # doubled triangle; K_{3,2}+e as K4 with one edge subdivided is checked below too
T[1]=mk(5,[(0,1),(1,2),(2,3),(3,4),(4,0),(0,2),(1,4)])
for k in range(3,n): T.append(mk(k+1,[(0,i) for i in range(1,k+1)]+[(i,i%k+1) for i in range(1,k+1)]))
def has(m,t):
    k,E=t
    return any(all(m[(min(q[a],q[b]),max(q[a],q[b]))]>=c for (a,b),c in E.items()) for q in itertools.permutations(range(n),k)) if k<=n else False
tot=bad=forest=0; seen=set(); fail=[]
for v in itertools.product(range(mx+1),repeat=len(prs)):
    m=dict(zip(prs,v)); deg=[sum(m[p] for p in prs if x in p) for x in range(n)]
    if min(deg)<3 or deg!=sorted(deg): continue
    H=nx.Graph(); H.add_nodes_from(range(n)); H.add_edges_from(p for p in prs if m[p])
    if not nx.is_connected(H) or nx.is_bipartite(H): continue
    tot+=1
    if any(not cyc(m,set(range(n))-{h}) for h in range(n)): forest+=1; continue
    if any(cyc(m,S) and cyc(m,set(range(n))-set(S)) for r in range(2,n//2+1) for S in itertools.combinations(range(n),r)): continue
    if any(has(m,t) for t in T): continue
    fail.append(v)
print('n=%d mult<=%d: graphs %d, G-h forest %d, unexplained %d'%(n,mx,tot,forest,len(fail)),fail[:3],flush=True)
