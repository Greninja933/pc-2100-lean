"""Deterministic geometry checks, with no configuration enumeration or circuit simulation.
The witness radii and anchor filling follow Damböck #5918, sections 3 to 4.
"""
from random import Random

def layers(side):
    return [[((i,j),((i+1)%side,j)) if t<2 else ((j,i),(j,(i+1)%side))
             for i in range(t%2,side,2) for j in range(side)] for t in range(4)]

def exercise(m,T,rng):
    d=4*T
    l=2*m
    n=l*l
    match=layers(l)
    g={(i,j):[] for i in range(l) for j in range(l)}
    for pairs in match:
        assert len(pairs)*2==n
        assert len({v for pair in pairs for v in pair})==n
        for u,v in pairs:
            g[u].append(v)
            g[v].append(u)
    assert all(len(set(neighbors))==4 for neighbors in g.values())
    def ball(seed,r):
        # Coordinate boxes of radius r, including wraparound, as in 21Box.
        offsets=range(-r,r+1)
        return {((i+x)%l,(j+y)%l) for (i,j) in seed for x in offsets for y in offsets}
    core=set()
    blocked=set()
    centers=[]
    # Test packed collections with room for public and enclosed exterior components.
    vs=list(g)
    rng.shuffle(vs)
    for u in vs:
        if u in blocked: continue
        centers.append(u)
        blocked.update(ball([u],2*d+4))
        core.update(ball([u],2*d+5))
        if len(centers)==max(1,n//(12*d+20)**2): break
    k=len(centers)
    anchors=set(g)-ball(centers,3*d+5)
    outside=set(g)-core
    filled=set(core)
    kept=[]
    while outside:
        root=outside.pop()
        comp={root}
        queue=[root]
        while queue:
            for v in g[queue.pop()]:
                if v in outside:
                    queue.append(v)
                    outside.remove(v)
                    comp.add(v)
        if comp & anchors: kept.append(comp)
        else: filled.update(comp)
    active=filled.copy()
    for t in reversed(range(d)):
        for a,b in match[t%4]:
            if a in active or b in active: active.update((a,b))
    assert anchors.isdisjoint(active)
    assert all((comp & anchors)-active for comp in kept)
    assert active <= ball(centers,4*d+5)
    assert len(active)<=k*(8*d+11)**2
    pool=ball(centers,4*d+5)
    edges=sum(u in pool or v in pool for pairs in match for u,v in pairs)
    assert edges<=k*2**14*T*T
    disjoint=set()
    for v in centers:
        B=ball([v],d+1)
        assert not (B&disjoint)
        disjoint.update(B)
    print(m,T,n,k,len(core),len(filled),len(kept),len(anchors),len(active),edges)

if __name__=="__main__":
    rng=Random(2100)
    print("m T n k core filled components anchors active candidate_edges")
    for m,T in [(2,1),(4,2),(8,1),(9,1),(13,1),(14,1),(17,1),(18,1),(19,1),(23,2),(49,1),(80,2),(100,3)]:
        exercise(m,T,rng)
