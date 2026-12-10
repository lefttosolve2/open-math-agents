"""Exact crossing number for a 16-leaf tanglegram witness."""
import json
from math import comb

def tree(a, b):
    if b-a == 1:
        return a
    m = (a+b)//2
    return (tree(a,m), tree(m,b))

def layouts(t):
    if isinstance(t, int):
        return [(t,)]
    a, b = map(layouts, t)
    return [x+y for x in a for y in b] + [y+x for x in a for y in b]

def groups(t):
    if isinstance(t, int):
        return (t,), []
    a, ga = groups(t[0])
    b, gb = groups(t[1])
    return a+b, ga+gb+[tuple((x,y) for x in a for y in b)]

def newick(t):
    return str(t) if isinstance(t, int) else "(" + ",".join(map(newick,t)) + ")"

def run():
    p = [6,8,14,2,4,12,0,10,7,9,15,3,5,13,1,11]
    n = len(p)
    left = right = tree(0,n)
    leaves, g = groups(right)
    assert sorted(leaves) == sorted(p) == list(range(n))
    assert sum(map(len,g)) == comb(n,2)
    best = comb(n,2)
    a,b = map(layouts,left)
    assert len(a)*len(b) == 2**(n-2)
    for x in a:
        for y in b:
            rank = [0]*n
            for i,j in enumerate(x+y):
                rank[p[j]]=i
            val=0
            for v in g:
                inv=sum(rank[i]>rank[j] for i,j in v)
                val+=min(inv,len(v)-inv)
            best=min(best,val)
    assert best == 46
    print(json.dumps({"n":n,"left":newick(left)+";","right":newick(right)+";","matching":p,
                      "crossing_number":best}))
    print(json.dumps({"interval":[str(best),str(best)]}))

if __name__ == "__main__":
    run()
