"""Rational certificate for the critical coupling of the cubic Ising ferromagnet."""

# Base verifier: futurum-dev, PR lefttosolve2/open-math-agents#222643,
# head e92aa68f7f1f30dad369f9ee6decb63007008f4a (run.py Git blob
# 29d3a7705e5acd9848f8dd0022a6df1e885e5d3f). See README.md.
# Prism panels and initial detours: rough93, PR #243473; see README.md.
# This contribution: disjoint depth-three ladders and independent graph spin sums.
import os
for _key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[_key] = "1"
import itertools
import json
import mmap
import resource
import sys
import time
import numpy as np
from fractions import Fraction

# Sizes are allocation hints. Every generated layer must fill the allocation exactly.
FULL = [1,1,2,6,22,92,402,1832,8453,39640,176454,711310,2508425,7696854,
        20100668,44010674,73174718,81100527]
CHUNK = 65536
pop = np.array([i.bit_count() for i in range(256)], np.uint8)
directions = np.arange(6, dtype=np.uint8)
bits = (1 << directions).astype(np.uint8)
delta = np.array([[int(d==2*k)-int(d==2*k+1) for k in range(3)] for d in range(6)],
                 np.int32)
clock = time.monotonic
start_time = clock()


def report(*args):
    print(round(clock()-start_time, 2), *args, flush=True)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def frames():
    perms = []
    for order in itertools.permutations(range(3)):
        for signs in itertools.product(range(2), repeat=3):
            perms.append(tuple(2*order[d//2]+((d & 1)^signs[d//2]) for d in range(6)))
    mapped = np.empty((4,48,6),np.uint8)
    frame = np.empty_like(mapped)
    for axes in range(4):
        for j,p in enumerate(perms):
            for e,d in enumerate(p):
                q = list(range(6))
                if d//2 >= axes:
                    for sign in range(2):
                        q[2*axes+sign] = 2*(d//2)+sign
                        q[2*(d//2)+sign] = 2*axes+(sign^(d&1))
                mapped[axes,j,e] = q[d]
                frame[axes,j,e] = perms.index(tuple(q[t] for t in p))
    return mapped, frame


MAPPED, FRAME = frames()


def pack(x,y,z,nx,ny,frame):
    return ((x+16) | ((y+16)<<5) | ((z+16)<<10) |
            (nx<<15) | (ny<<20) | (frame.astype(np.int32)<<25)).astype(np.uint32)


def array(length, dtype):
    """Release large transient buffers to the OS when their last view disappears."""
    size = length*np.dtype(dtype).itemsize
    if size < 8*1024*1024:
        return np.empty(length,dtype)
    return np.ndarray(length,dtype=dtype,buffer=mmap.mmap(-1,size))


class Offsets:
    """First-child indices, sampled every 32 rows. A row has at most six children."""
    def __init__(self, n):
        self.low = array(n+1, np.uint8)
        self.high = array(n//32+1, np.uint32)

    def write(self, lo, values):
        hi = lo+len(values)
        first = (-lo)%32
        self.high[(lo+first)//32:(hi+31)//32] = values[first::32]
        small = values-self.high[np.arange(lo,hi,dtype=np.uint32)>>5]
        require(not len(small) or int(small.max())<=186, "bad directory offset")
        self.low[lo:hi] = small

    def get(self, ids):
        return self.high[ids>>5]+self.low[ids]

    def span(self, lo, hi):
        return self.low[lo:hi+1]+self.high[np.arange(lo,hi+1,dtype=np.uint32)>>5]


class FourBitCodes:
    """Losslessly pack a layer whose codes fall in 16 consecutive values."""
    def __init__(self,codes,bias):
        self.bias = bias
        self.pairs = array((len(codes)+1)//2,np.uint8)
        for lo in range(0,len(codes),CHUNK):
            block = codes[lo:lo+CHUNK]
            require(block.min()>=bias and block.max()<bias+16,"four-bit code overflow")
            digits = block-bias
            pairs = digits[::2].copy()
            pairs[:len(digits)//2] |= digits[1::2]<<4
            self.pairs[lo//2:lo//2+len(pairs)] = pairs

    def __getitem__(self,selection):
        lo,hi = selection.start,selection.stop
        out = np.empty(hi-lo,np.uint8)
        even = lo+(lo%2)
        odd = lo+1-(lo%2)
        out[even-lo::2] = self.pairs[even//2:(hi+1)//2] & 15
        out[odd-lo::2] = self.pairs[odd//2:hi//2] >> 4
        return out+self.bias if self.bias else out


class LastOffsets:
    """One byte per pair of offsets: six bits for the even row, two for its degree."""
    def __init__(self,directory):
        self.high = directory.high
        old = directory.low
        self.pairs = array((len(old)+1)//2,np.uint8)
        for lo in range(0,len(old),CHUNK):
            block = old[lo:lo+CHUNK]
            evens = block[::2].copy()
            require(evens.max()<=63,"terminal pair offset overflow")
            degree = block[1::2].astype(np.int16)-evens[:len(block)//2]
            require(not len(degree) or (degree.min()>=0 and degree.max()<=2),
                    "terminal parent degree overflow")
            evens[:len(degree)] |= degree.astype(np.uint8)<<6
            self.pairs[lo//2:lo//2+len(evens)] = evens

    def get(self,ids):
        pair = self.pairs[ids>>1]
        return self.high[ids>>5]+(pair & 63)+(ids & 1)*(pair>>6)

    def span(self,lo,hi):
        return self.get(np.arange(lo,hi+1,dtype=np.uint32))


class Graph:
    """The chronological trie, with links F deleting the oldest step."""
    def __init__(self, sizes, anchor=13, anchor_batch=8192):
        self.sizes = sizes
        self.anchor = min(anchor,len(sizes)-1)
        self.anchor_batch = anchor_batch
        self.code = [np.zeros(1,np.uint8),np.zeros(1,np.uint8)]
        self.fail = [None,np.zeros(1,np.uint32)]
        self.offset = [Offsets(1)]
        self.offset[0].write(0,np.array([0,1],np.uint32))
        self.extra = [None]
        prev_mask = np.array([1],np.uint8)
        geom = pack(1,0,0,1,0,np.array([0],np.uint32))
        K = len(sizes)
        for a in range(1,K):
            n = sizes[a]
            terminal = a==K-1
            nxt = 0 if terminal else sizes[a+1]
            mask = None if terminal else array(n,np.uint8)
            if not terminal:
                self.offset.append(Offsets(n))
                self.code.append(array(nxt,np.uint8))
                if a+1<=self.anchor:
                    self.fail.append(array(nxt,np.uint32))
            # At the last level all endpoints are neighbours of the origin.
            gnext = array(nxt,np.uint16 if a==K-2 else np.uint32)
            extras, factors = [], []
            offset = 0
            for lo,hi,suffix in self.chunks(a):
                old_mask = prev_mask[suffix]
                if terminal:
                    compact = geom[lo:hi]
                    e = compact & 7
                    sd = MAPPED[compact>>9,(compact>>3)&63,e]
                    bit = bits[sd]
                    require(np.all(old_mask & bit), "terminal rotation missing")
                    rank = pop[old_mask & (bit-1)]
                    self.code[a][lo:hi] |= (rank+1)<<3
                    continue
                old_base = self.offset[a-1].get(suffix)
                g = geom[lo:hi].astype(np.int32)
                x,y,z = [(g>>k & 31)-16 for k in (0,5,10)]
                nx,ny = [(g>>k & 31) for k in (15,20)]
                nz = a-nx-ny
                fr = g>>25
                used = (nx>0).astype(np.uint8)+(ny>0)+(nz>0)
                suffix_used = used-(nx==1)
                valid = np.empty((hi-lo,6),bool)
                ranks = np.empty((hi-lo,6),np.uint8)
                gs = np.empty((hi-lo,6),gnext.dtype)
                hit_code = np.zeros(hi-lo,np.uint8)
                for e,(dx,dy,dz) in enumerate(delta):
                    sd = MAPPED[suffix_used,fr,e]
                    sb = bits[sd]
                    rank = pop[old_mask & (sb-1)]
                    ranks[:,e] = rank
                    xx,yy,zz = x+dx,y+dy,z+dz
                    ax,ay,az = abs(xx),abs(yy),abs(zz)
                    dist = ax+ay+az
                    eligible = (e<=2*used) & ((old_mask & sb)!=0)
                    hit = dist==0
                    if np.any(hit):
                        require(np.all(eligible[hit]), "closing edge missing from suffix")
                        hit_code[hit] = (rank[hit]+1)<<3
                    cx,cy,cz = nx+(e//2==0),ny+(e//2==1),nz+(e//2==2)
                    budget = a+1+dist
                    ok = budget<=K
                    valid[:,e] = eligible & ~hit & ok
                    new_frame = FRAME[suffix_used,fr,e]
                    if a==K-2:
                        # The direction from a unit endpoint back to the oldest site.
                        close_dir = (xx==1)+2*(yy==-1)+3*(yy==1)+4*(zz==-1)+5*(zz==1)
                        next_axes = (cx>1).astype(np.uint16)+(cy>0)+(cz>0)
                        gs[:,e] = close_dir+(new_frame.astype(np.uint16)<<3)+(next_axes<<9)
                    else:
                        gs[:,e] = pack(xx,yy,zz,cx,cy,new_frame)
                self.code[a][lo:hi] |= hit_code
                m = (valid*bits).sum(axis=1,dtype=np.uint8)
                mask[lo:hi] = m
                count = np.cumsum(pop[m],dtype=np.uint32)
                width = int(count[-1])
                require(offset+width<=nxt, "layer exceeds allocation")
                base = count-pop[m]+offset
                self.offset[a].write(lo,base)
                stop = offset+width
                self.code[a+1][offset:stop] = ranks[valid]
                gnext[offset:stop] = gs[valid]
                if a+1<=self.anchor:
                    self.fail[a+1][offset:stop] = np.repeat(old_base,pop[m])+ranks[valid]
                rows,es = np.nonzero(valid & (directions==2*used[:,None]))
                if len(rows):
                    extras.append(base[rows]+pop[m[rows] & (bits[es]-1)])
                    factors.append((2*(3-used[rows])).astype(np.int32))
                offset = stop
            require(offset==nxt,"layer size mismatch")
            if not terminal:
                self.offset[a].write(n,np.array([nxt],np.uint32))
            if extras:
                self.extra.append((np.concatenate(extras),np.concatenate(factors)))
            else:
                self.extra.append(None)
            prev_mask,geom = mask,gnext
            if n>100000:
                report("generated layer",a,n)

        # Even ages have even displacement parity, so no closing direction.
        for age in range(2,K-1,2):
            self.code[age] = FourBitCodes(self.code[age],0)
        self.code[-1] = FourBitCodes(self.code[-1],8)
        self.offset[-1] = LastOffsets(self.offset[-1])

    def chunks(self, a):
        if a<=self.anchor:
            for lo in range(0,self.sizes[a],CHUNK):
                hi = min(lo+CHUNK,self.sizes[a])
                yield lo,hi,self.fail[a][lo:hi]
            return
        # Each fixed range at the anchor has consecutive descendants on every level.
        for start in range(0,self.sizes[self.anchor],self.anchor_batch):
            lo,hi = start,min(start+self.anchor_batch,self.sizes[self.anchor])
            f = self.fail[self.anchor][lo:hi]
            for k in range(self.anchor,a):
                b = self.offset[k].span(lo,hi)
                lo,hi = int(b[0]),int(b[-1])
                if hi==lo:
                    break
                f = (np.repeat(self.offset[k-1].get(f),np.diff(b))+
                     (self.code[k+1][lo:hi]&7))
            if hi!=lo:
                yield lo,hi,f

    def corrections(self,a,lo,hi,f,weights):
        """Tx(s)-Tx(Fs), using only old weights at levels a and a+1."""
        current = weights[a]
        base = self.offset[a-1].get(f)
        if a+1==len(self.sizes):
            hits = self.code[a][lo:hi]>>3
            return -current[base+(hits-1)].astype(np.int32)
        corr = np.zeros(hi-lo,np.int32)
        if a%2:
            hits = self.code[a][lo:hi]>>3
            hit = hits!=0
            corr[hit] = -current[base[hit]+(hits[hit]-1)].astype(np.int32)
        child = self.offset[a].span(lo,hi)
        first,stop = int(child[0]),int(child[-1])
        if a+1<=self.anchor:
            shorter = self.fail[a+1][first:stop]
        else:
            shorter = np.repeat(base,np.diff(child))+(self.code[a+1][first:stop]&7)
        dif = weights[a+1][first:stop].astype(np.int32)-current[shorter].astype(np.int32)
        if self.extra[a] is not None:
            ids,fac = self.extra[a]
            left,right = np.searchsorted(ids,[first,stop])
            dif[ids[left:right]-first] *= fac[left:right]
        prefix_sum = np.empty(stop-first+1,np.int64)
        prefix_sum[0] = 0
        np.cumsum(dif,dtype=np.int64,out=prefix_sum[1:])
        corr += np.diff(prefix_sum[child-first]).astype(np.int32)
        return corr



from bisect import bisect_right
from functools import lru_cache


# A slow oracle. Physical steps, coordinates, symmetry and suffix trimming here
# are independent of the frame table, trie and row-difference implementation.
ORACLE_STEPS = ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
KNOWN = (6,30,150,726,3534,16926,81390,387966,1853886,8809878)


def canonical(word):
    names = {}
    result = []
    for d in word:
        axis, sign = divmod(d,2)
        if axis not in names:
            names[axis] = 2*len(names)+sign
        result.append(names[axis]^sign)
    return tuple(result)


def oracle(word,k):
    points = [(0,0,0)]
    x=y=z=0
    for d in word:
        dx,dy,dz = ORACLE_STEPS[d]
        x,y,z = x+dx,y+dy,z+dz
        points.append((x,y,z))
    for direction,(dx,dy,dz) in enumerate(ORACLE_STEPS):
        nx,ny,nz = x+dx,y+dy,z+dz
        if (nx,ny,nz) in points:
            continue
        extended = word+(direction,)
        for j,(ox,oy,oz) in enumerate(points):
            if len(extended)-j+abs(nx-ox)+abs(ny-oy)+abs(nz-oz)<=k:
                successor = canonical(extended[j:])
                yield direction,successor,j==0 and successor==extended
                break
        else:
            raise RuntimeError("oracle lost one-step suffix")


def closing_weights(g,a,lo,hi,f,weights):
    """Contribution lost by a move onto the oldest vertex."""
    if a%2==0:
        return np.zeros(hi-lo,np.int32)
    rank = g.code[a][lo:hi]>>3
    if a==len(g.sizes)-1:
        return weights[a][g.offset[a-1].get(f)+(rank-1)].astype(np.int32)
    out = np.zeros(hi-lo,np.int32)
    hit = rank!=0
    out[hit] = weights[a][g.offset[a-1].get(f[hit])+(rank[hit]-1)]
    return out


def warm_start(g,weights,last,rounds):
    """Approximate v(Fs)-v(s) from the leaves up; integrate from the root down."""
    p, q = 47272, 10000
    sizes = g.sizes[:last+1]
    # Save the terminal gaps before the first old leaf weight is overwritten.
    gap=[array(n,np.uint16) for n in sizes]
    for it in range(rounds):
        for a in range(last-1,0,-1):
            for lo,hi,f in g.chunks(a):
                total = closing_weights(g,a,lo,hi,f,weights)
                b = g.offset[a].span(lo,hi)
                begin,end = int(b[0]),int(b[-1])
                if a+1==last:
                    if last<=g.anchor:
                        cf = g.fail[last][begin:end]
                    else:
                        cf = np.repeat(g.offset[a-1].get(f),np.diff(b))+(g.code[last][begin:end]&7)
                    contributions = (closing_weights(g,last,begin,end,cf,weights)*q+p//2)//p
                    gap[last][begin:end] = contributions
                else:
                    contributions = gap[a+1][begin:end].astype(np.int32)
                if g.extra[a] is not None:
                    ids,factors = g.extra[a]
                    left,right = np.searchsorted(ids,[begin,end])
                    contributions[ids[left:right]-begin] *= factors[left:right]
                prefix = np.empty(end-begin+1,np.int64)
                prefix[0] = 0
                np.cumsum(contributions,dtype=np.int64,out=prefix[1:])
                total += np.diff(prefix[b-begin]).astype(np.int32)
                gap[a][lo:hi] = np.minimum(65535,(total.astype(np.int64)*q+p//2)//p)
        gap[0][0] = weights[0][0] = 54000
        for a in range(1,last+1):
            for lo,hi,f in g.chunks(a):
                proposal = np.maximum(1,gap[a-1][f].astype(np.int32)-gap[a][lo:hi])
                alpha = (6,10,7,12)[it%4]
                if alpha==10:
                    new = np.minimum(proposal,65000)
                else:
                    old = weights[a][lo:hi].astype(np.int32)
                    new = np.clip(old+(alpha*(proposal-old)+5)//10,1,65000)
                if a!=last:
                    gap[a][lo:hi] = proposal
                weights[a][lo:hi] = new
    report("warm start through age",last,"sweeps",rounds)


from fractions import Fraction as Q
from itertools import combinations, product

UNIT = 10**12
U0 = Q(21336,100000)
PANELS = 64
# The four axial neighbours in a transverse plane are in opposite pairs.
RING = [(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,1),(1,-1),(-1,-1)]
HALF = [(0,0,0)]+[(0,y,z) for y,z in RING]+[(-1,0,0)]+[(-1,y,z) for y,z in RING[:4]]
def distance(x,y):
    return sum(abs(a-b) for a,b in zip(x,y))

def half_transforms(q, u, sample):
    """Conditional spin sums with hub +, then unnormalised Walsh transform."""
    edges = [(i,j) for i,j in combinations(range(14),2) if distance(HALF[i],HALF[j])==1]
    require(len(edges)==21,"half prism edge count")
    states = np.arange(8192,dtype=np.uint32).reshape(32,256)*2
    disagreements = [((states>>i)^(states>>j)) & 1 for i,j in edges]
    total = sum(disagreements)
    result = []
    for mask in range(32):
        marked = [1]+[(mask>>i)&1 for i in range(4)]+[1]*4+[mask>>4]+[1]*4
        small = [v for v,(i,j) in zip(disagreements,edges) if marked[i] and marked[j]]
        count = len(small)
        neg = sum(small)
        indices = (neg*(22-count)+total-neg).astype(np.int32)
        hist = np.zeros((256,(count+1)*(22-count)),np.int32)
        np.add.at(hist,(np.arange(256)[None,:],indices),1)
        cols, exps = np.nonzero(hist)
        # Sparse spin histogram. NumPy object arithmetic uses Python integers.
        active = np.unique(exps)
        entries = []
        for s in sample:
            lut = [(q-s)**(int(e)//(22-count))*(q+s)**(count-int(e)//(22-count))*
                   (q-u)**(int(e)%(22-count))*(q+u)**(21-count-int(e)%(22-count))
                   for e in active]
            # Direct indexed spin sum, compressed to nonzero histogram entries.
            terms = np.array(lut,object)[np.searchsorted(active,exps)]*hist[cols,exps]
            vec = np.add.reduceat(terms,np.searchsorted(cols,np.arange(256)))
            for j in range(8):
                view = vec.reshape(-1,2,1<<j)
                a,b = view[:,0].copy(),view[:,1].copy()
                view[:,0],view[:,1] = a+b,a-b
            require(vec.min()>=0,"negative half polynomial")
            entries.append(vec)
        result.append(np.array(entries,object))
    return result

def prism_orbits():
    perms = []
    for swap,sy,sz in product((0,1),(1,-1),(1,-1)):
        tr = [RING.index((sy*(z if swap else y),sz*(y if swap else z))) for y,z in RING[:4]]
        perms.append([sum(((m>>i)&1)<<tr[i] for i in range(4))+(m&16) for m in range(32)])
    return {(a,b):min((min(p[a],p[b]),max(p[a],p[b])) for p in perms)
            for a,b in product(range(32),repeat=2)}

def audit_prism(h1,h2,even,odd,q,u):
    # At s=0 enumerate all spins on the incident vertices of the surviving bonds.
    pts = HALF+[(1-t,y,z) for t,y,z in HALF]
    def marks(m):
        return [1]+[m>>j&1 for j in range(4)]+[1]*4+[m>>4]+[1]*4
    occ = marks(h1)+marks(h2)
    edges = [(i,j) for i,j in combinations(range(28),2)
             if distance(pts[i],pts[j])==1 and not (occ[i] and occ[j])]
    used = sorted({0,14}.union(*edges))
    require(len(used)<=22,"spin audit too large")
    edges = [(used.index(i),used.index(j)) for i,j in edges]
    neg = np.zeros(1<<len(used),np.int32)
    states = np.arange(len(neg))
    for i,j in edges:
        neg += ((states>>i)^(states>>j))&1
    sign = 1-2*(((states>>used.index(0))^(states>>used.index(14)))&1)
    z=n=0
    for k in range(len(edges)+1):
        weight = (q-u)**k*(q+u)**(len(edges)-k)
        z += weight*int(np.count_nonzero(neg==k))
        n += weight*int(sign[neg==k].sum())
    require(z*odd==n*even and n>0,"independent prism spin audit")


GADGETS = 2

"""Exact local replacement of prism routes by disjoint two-leg ladders."""

LADDER_DEPTH = 3

def ladder_rung(s, q):
    """Unnormalized even/odd polynomials of the internal ladder."""
    even, odd = q, s
    for _ in range(LADDER_DEPTH - 1):
        even, odd = q**3*even+s**3*odd, s*q*q*even+s*s*q*odd
    return even, odd


def bridge_gadget_weights(s, u, q, a, b):
    even, odd = ladder_rung(s, q)
    result = []
    for d, (y, z) in enumerate(RING):
        ma = (a >> d) & 1 if d < 4 else 1
        mb = (b >> d) & 1 if d < 4 else 1
        direct = s if ma and mb else u
        left, right = (s if ma else u), (s if mb else u)
        route_even, route_odd = q*q*even, left*right*odd
        e, n = q, direct
        for _ in range(abs(y)+abs(z)):
            e, n = e*route_even+n*route_odd, e*route_odd+n*route_even
        result.append((e, n))
    return result


def ladder_vertices(y, z, axis):
    return [(x, y+k*(1 if y>0 else -1) if axis==1 else y,
             z+k*(1 if z>0 else -1) if axis==2 else z)
            for k in range(1,LADDER_DEPTH+1) for x in (0,1)]


def audit_gadget_geometry():
    original = set(HALF + [(1-t,y,z) for t,y,z in HALF])
    external, all_edges = set(), set()
    ladders = 0
    for y,z in RING:
        for axis in (1,2):
            if (y,z)[axis-1] == 0:
                continue
            vertices = ladder_vertices(y,z,axis)
            require(len(vertices)==len(set(vertices))==2*LADDER_DEPTH,
                    "repeated ladder vertex")
            require(not (set(vertices)&(original|external)), "ladders intersect")
            row = [(0,y,z),(1,y,z)] + vertices
            edges = [(row[2*k],row[2*k+1]) for k in range(1,LADDER_DEPTH+1)]
            edges += [(row[2*k+x],row[2*(k+1)+x])
                      for k in range(LADDER_DEPTH) for x in (0,1)]
            require(all(distance(v,w)==1 for v,w in edges), "ladder nonedge")
            require(all(tuple(sorted(e)) not in all_edges for e in edges), "reused edge")
            all_edges.update(tuple(sorted(e)) for e in edges)
            external.update(vertices)
            ladders += 1
    require(ladders==12 and len(external)==24*LADDER_DEPTH, "ladder census")
    require(len(all_edges)==36*LADDER_DEPTH, "ladder edge census")
    report("disjoint ladders",ladders,"depth",LADDER_DEPTH,
           "total prism vertices",len(original|external))


def audit_bridge_weights(q,u,sample):
    # Literal spin sums on each ray, followed by multiplication over independent rays.
    # This uses the lattice graph rather than the elimination recurrence.
    for s in (sample[0],sample[1],sample[-1]):
        for a,b in ((0,0),(15,0),(0,15),(15,15)):
            weights = bridge_gadget_weights(s,u,q,a,b)
            for d,(y,z) in enumerate(RING):
                ma = (a>>d)&1 if d<4 else 1
                mb = (b>>d)&1 if d<4 else 1
                direct = s if ma and mb else u
                left, right = (s if ma else u),(s if mb else u)
                for sign in (-1,1):
                    total = q+sign*direct
                    rays = abs(y)+abs(z)
                    for _ in range(rays):
                        ray_sum = 0
                        for spins in product((-1,1),repeat=2*LADDER_DEPTH):
                            row = (1,sign)+spins
                            term = 1
                            for k in range(1,LADDER_DEPTH+1):
                                term *= q+s*row[2*k]*row[2*k+1]
                            for k in range(LADDER_DEPTH):
                                for x in (0,1):
                                    w = (left,right)[x] if k==0 else s
                                    term *= q+w*row[2*k+x]*row[2*(k+1)+x]
                            ray_sum += term
                        total *= ray_sum
                    e,n = weights[d]
                    require(total == 2**(2*LADDER_DEPTH*rays)*(e+sign*n),
                            "independent ladder spin sum")


def bridge_coefficients(s, u, q, a, b):
    coefficients = [1]
    for absent, present in bridge_gadget_weights(s, u, q, a, b):
        coefficients = [v*absent for v in coefficients] + [v*present for v in coefficients]
    return coefficients

def panel_cost(E, N, q, sample, j, refined):
    step = sample[j] - sample[j-2]
    midpoint = N[j-1]
    right = q*E[j] + sample[j]*N[j]
    old = UNIT*step*midpoint//right
    if not refined:
        return old
    left = q*E[j-2] + sample[j-2]*N[j-2]
    total = left + right
    numerator = 2*UNIT*step*(3*midpoint*total - (N[j]-midpoint)*(right-left))
    return max(old, numerator//(3*total*total))

def prism_table():
    orbit = prism_orbits()
    reps = sorted(set(orbit.values()))
    require(len(reps)==123,"prism symmetry count")
    q = 2*PANELS*U0.denominator
    u = 2*PANELS*U0.numerator
    sample = [i*U0.numerator for i in range(2*PANELS+1)]
    half = half_transforms(q,u,sample)
    tables = {}
    enriched = {}
    audit_gadget_geometry()
    audit_bridge_weights(q,u,sample)
    odd = np.array([m.bit_count()%2==1 for m in range(256)])
    masks = range(256)
    audited=0
    for a,b in reps:
        marked = 240+(a&b&15)
        powers = [(int(m&marked).bit_count(),int(m&~marked).bit_count()) for m in masks]
        coeffs = np.array([[s**i*u**j*q**(8-i-j) for i,j in powers] for s in sample],object)
        half_product = half[a]*half[b]
        terms = half_product*coeffs
        E,N = terms[:,~odd].sum(1),terms[:,odd].sum(1)
        require(min(E)>0 and min(N)>=0,"prism positivity")
        if (a,b) in ((7,7),(7,23),(23,23)):
            audit_prism(a,b,E[0],N[0],q,u)
            audited+=1
        if GADGETS:
            gadget_coeffs = np.array([bridge_coefficients(s,u,q,a,b) for s in sample],object)
            gadget_terms = half_product*gadget_coeffs
            E_new,N_new = gadget_terms[:,~odd].sum(1),gadget_terms[:,odd].sum(1)
            require(min(E_new)>0 and min(N_new)>=0,"enriched prism positivity")
            scale = q**(36*LADDER_DEPTH)
            require(E_new[0]==scale*E[0] and N_new[0]==scale*N[0],
                    "gadget normalization at zero")
        else:
            E_new,N_new = E,N
        tables[a,b] = sum(panel_cost(E,N,q,sample,j,False) for j in range(2,len(sample),2))
        enriched[a,b] = sum(max(panel_cost(E,N,q,sample,j,False),
                               panel_cost(E_new,N_new,q,sample,j,True))
                            for j in range(2,len(sample),2))
    require(audited==3,"missing spin audits")
    report("exact prism orbits",len(tables))
    return ({p:tables[r] for p,r in orbit.items()},
            {p:enriched[r] for p,r in orbit.items()})
# Charges in units of 10^-12. The optimiser does not enter this program.
AP = (0,4215222181,2714690300,1316371644,0,4215222181,2714690300,1434022110,743199235,0)
AC = (0,0,3001063752,2781200060,1819215790,0,3001063752,2898850527,2562415036,2107611085)
W = (1133354345,546788397,546788397,95511152,0)
TH = 1465812915
GAIN = 8430444182
GRID = 10**7
KAPPA = Q(UNIT,UNIT-TH)
def ceilq(x):
    return -(-x.numerator//x.denominator)

def finish_shape(a,b,c):
    if a==b and b==c: return 0
    if a==b or b==c: return 1
    if (a^1)==c: return 2
    return 4 if a==c else 3

def allocation(table):
    def endpoint(m):
        return (m&15).bit_count()+5*(m>>4)
    reduced = {}
    for (a,b),h in table.items():
        i,j = endpoint(a),endpoint(b)
        for d,e in product(range(5),repeat=2):
            if not (a>>d & b>>e & 1): continue
            tau = (0 if d==e else 1) if 4 in (d,e) else (2 if d==e else 4 if d^1==e else 3)
            require(AP[i]+AP[j]+W[tau]<=h,"A1")
        if min(a.bit_count(),b.bit_count())>=2:
            require(AC[i]+AC[j]<=h+TH,"A2")
        # Independent six-direction description, axial bond from +x to -x.
        left = [2,3,4,5,1]; right = [2,3,4,5,0]
        l = [d for k,d in enumerate(left) if a&(1<<k)]
        r = [e for k,e in enumerate(right) if b&(1<<k)]
        types = tuple(sorted((len(l)+4*(1 in l),len(r)+4*(0 in r))))
        for d,e in product(l,r):
            key = types+(finish_shape(d^1,0,e),)
            reduced[key] = min(h,reduced.get(key,h))
        if min(len(l),len(r))>=2:
            key = types+(5,)
            reduced[key] = min(h,reduced.get(key,h))
    for (i,j,t),h in reduced.items():
        charge = AC[i]+AC[j]-TH if t==5 else AP[i]+AP[j]+W[t]
        require(charge<=h,"grouped bond inequalities")
    hits=set()
    for mask in range(64):
        dirs=[d for d in range(6) if mask>>d&1]
        paired=sum((d^1) in dirs for d in dirs)
        for pair in combinations(dirs,2):
            cost=0
            for d in dirs:
                t=sum(e//2!=d//2 for e in dirs)+5*((d^1) in dirs)
                cost+=(AP if d in pair else AC)[t]
            require(cost>=GAIN,"A3")
            hits.add((len(dirs),paired,sum((d^1) in dirs for d in pair)))
    for n,b,k in hits:
        def term(count,charges,t):
            return count*charges[t] if count else 0
        require(term(k,AP,n+3)+term(2-k,AP,n-1)+term(b-k,AC,n+3)+
                term(n-b-2+k,AC,n-1)>=GAIN,"grouped vertex inequalities")
    require(len(hits)==12 and min(AP+AC+W+(TH,GAIN))>=0,"allocation coverage")

OMEGA = [1-Q(w,UNIT)+Q(w,UNIT)**2/2 for w in W]+[Q(1)]
FACT = np.array([ceilq(GRID*om*KAPPA**j) for om in OMEGA for j in range(8)],np.int64)

class Joint:
    """One byte per nonterminal state; recover terminal labels from their suffix."""
    def __init__(self,g):
        self.g=g
        self.tag=[np.array([40],np.uint8)]
        words=[()]
        for a in range(1,len(g.sizes)-1):
            layer=array(g.sizes[a],np.uint8)
            if a<=3:
                words=[t for w in words for _,t,keep in oracle(w,len(g.sizes)) if keep]
                for i,w in enumerate(words):
                    avail=sum(1 for _ in oracle(w,len(g.sizes)))
                    layer[i]=8*(finish_shape(*w) if a==3 else 5)+5-avail
            else:
                for lo,hi,f in g.chunks(a):
                    layer[lo:hi]=self.tag[-1][f]+((g.code[a][lo:hi]>>3)!=0)
            require((layer%8).max()<=5,"invalid contact count")
            self.tag.append(layer)


    def get(self,a,lo,hi,f):
        if a<len(self.tag):
            return self.tag[a][lo:hi]
        return self.tag[-1][f]+1

class PackedRows:
    """Exact unsigned row sums for the penultimate layer."""
    def __init__(self,n):
        self.low=array(n,np.uint16)
        self.high=array(n,np.uint8)

    def __len__(self):
        return len(self.low)

    def __setitem__(self,idx,values):
        require(values.min()>=0 and values.max()<2**21,"row sum packing")
        self.low[idx]=values & 65535
        self.high[idx]=values>>16

    def __getitem__(self,idx):
        return self.low[idx].astype(np.int32)+(self.high[idx].astype(np.int32)<<16)


HIGH_DIGITS=np.array([[(i>>(2*j))&3 for j in range(4)] for i in range(256)],np.uint8)


class QuarterWeights:
    """An 18-bit integer split into a 16-bit low word and two packed high bits."""
    def __init__(self,n):
        self.low=array(n,np.uint16)
        self.top=array((n+3)//4,np.uint8)
        self.top.fill(0)

    def __setitem__(self,idx,v):
        lo,hi=idx.start,idx.stop
        require(int(v.min())>=2000 and int(v.max())<2**18,"18-bit weight overflow")
        self.low[idx]=v & 65535
        digit=(v>>16).astype(np.uint8)
        # Streaming writes arrive in order, but chunk boundaries need not align.
        left=min(hi,lo+(-lo)%4)
        right=max(left,hi-hi%4)
        for k in itertools.chain(range(lo,left),range(right,hi)):
            self.top[k//4] |= digit[k-lo]<<((k%4)*2)
        if right>left:
            d=digit[left-lo:right-lo].reshape(-1,4)
            self.top[left//4:right//4]=d[:,0] | (d[:,1]<<2) | (d[:,2]<<4) | (d[:,3]<<6)

    def __getitem__(self,idx):
        if isinstance(idx,slice):
            start=idx.start%4
            digits=HIGH_DIGITS[self.top[idx.start//4:(idx.stop+3)//4]].reshape(-1)
            high=digits[start:start+idx.stop-idx.start]
        else:
            high=(self.top[idx>>2]>>((idx&3)*2)) & 3
        return self.low[idx].astype(np.int32)+(high.astype(np.int32)<<16)

RATE = 47265000
CAP_NUM = 47265500

def power_weight(tag,row,factor,fine):
    result=np.maximum(2000 if fine else 500,(factor[tag]*row+RATE//2)//RATE+1)
    if not fine:
        require(result.max()<=65535,"16-bit weight overflow")
    return result

def joint_pass(g,joint,w,verify=False,fine=False,scale=1):
    # Once level a is summed, free its old weights. Those exact row sums serve
    # the next level before we turn them into new weights. At the terminal
    # level the new weights can be packed immediately, in a separate buffer.
    factor=FACT*scale
    prev=np.array([6*int(w[1][0])],np.int32)
    root=int(w[0][0])
    cap=ceilq(Q(GRID*int(prev[0]),root))
    maxsum=int(prev[0]); minw=root; checked=1
    w[0]=None
    for a in range(1,len(w)):
        terminal=a==len(w)-1
        n=g.sizes[a]
        packed=None
        if terminal and not verify:
            packed=QuarterWeights(n) if fine else array(n,np.uint16)
        if a==len(w)-2:
            sums=PackedRows(n)
        else:
            sums=None if terminal else array(n,np.int32)
        end=0
        for lo,hi,f in g.chunks(a):
            require(lo==end and hi>lo,"row coverage")
            end=hi
            row=prev[f]+g.corrections(a,lo,hi,f,w)
            if verify:
                weight=w[a][lo:hi]
                tag=joint.get(a,lo,hi,f)
                require(tag.max()<48 and (tag%8).max()<=5,"bad diagonal")
                require(weight.min()>0 and row.min()>=0,"invalid row")
                minw=min(minw,int(weight.min()))
                maxsum=max(maxsum,int(row.max()))
                cap=max(cap,int(((FACT[tag]*row+weight-1)//weight).max()))
            if not terminal:
                sums[lo:hi]=row
            elif not verify:
                tag=joint.get(a,lo,hi,f)
                v=power_weight(tag,row,factor,fine)
                packed[lo:hi]=v
        checked+=end
        require(end==n,"missing rows")
        w[a]=packed
        if not verify:
            w[a-1]=QuarterWeights(len(prev)) if fine else array(len(prev),np.uint16)
            for lo in range(0,len(prev),CHUNK):
                hi=min(len(prev),lo+CHUNK)
                tag=joint.tag[a-1][lo:hi]
                v=power_weight(tag,prev[lo:hi],factor,fine)
                w[a-1][lo:hi]=v
        prev=sums
    if verify:
        require(checked==sum(g.sizes),"row count")
        require(minw*UNIT>=TH*maxsum,"subset maximum condition")
        report("verified rows",checked,"maximum quotient rounded up",cap,"grid",GRID,
               "minimum weight",minw,"maximum adjacency sum",maxsum)
    return cap

def construct(g):
    w=[array(n,np.uint16) for n in g.sizes]
    for level in w: level.fill(54000)
    previous=12
    for last,rounds in ((12,12),(14,4),(16,2),(17,5)):
        for a in range(previous+1,last+1):
            for lo,hi,f in g.chunks(a):
                v=w[a-1][f].astype(np.int32)
                closing=(g.code[a][lo:hi]>>3)!=0
                w[a][lo:hi]=np.maximum(1,v-closing*((211*v+500)//1000))
        warm_start(g,w,last,rounds)
        previous=last
    for level in w:
        np.maximum(level,500,out=level)
    return w


def audit_integrals(table):
    """Sum all even and two-source edge sets on three full prisms independently."""
    # Orient the hub bond along z. Build a tree and identify edges by bit positions.
    sites=[(x,y,z) for z in (-1,0,1,2) for x in (-1,0,1) for y in (-1,0,1)
           if z in (0,1) or abs(x)+abs(y)<=1]
    v,w=(0,0,0),(0,0,1)
    edges=[(p,r) for p,r in combinations(sites,2)
           if distance(p,r)==1 and {p,r}!={v,w}]
    path={v:0}
    tree=set()
    queue=[v]
    for p in queue:
        for e,(a,b) in enumerate(edges):
            r=b if a==p else a if b==p else None
            if r is not None and r not in path:
                path[r]=path[p]^(1<<e)
                tree.add(e)
                queue.append(r)
    basis=[path[a]^path[b]^(1<<e) for e,(a,b) in enumerate(edges) if e not in tree]
    require(len(path)==28 and len(edges)==50 and len(basis)==23,"cycle space dimension")
    def subsets(vectors):
        masks=np.zeros(1<<len(vectors),np.uint64)
        for j,b in enumerate(vectors):
            masks[1<<j:2<<j]=masks[:1<<j]^np.uint64(b)
        return masks
    def marked_edges(a,b):
        unmarked=set()
        for z,h in ((0,a),(1,b)):
            nbs=[(1,0,z),(-1,0,z),(0,1,z),(0,-1,z),(0,0,3*z-1)]
            unmarked.update(p for i,p in enumerate(nbs) if not h&(1<<i))
        return np.uint64(sum(1<<k for k,(x,y) in enumerate(edges)
                             if x not in unmarked and y not in unmarked))
    patterns=[(16,16),(31,31),(1,22)]
    marked=[marked_edges(*p) for p in patterns]
    hist=np.zeros((3,2,51*51),np.int64)
    def count(x):
        if hasattr(np,"bitwise_count"):
            return np.bitwise_count(x).astype(np.int32)
        return pop[x.view(np.uint8).reshape(-1,8)].sum(1,dtype=np.int32)
    low=subsets(basis[:16])
    for upper in subsets(basis[16:]):
        for parity,shift in enumerate((0,path[w])):
            masks=low^(upper^np.uint64(shift))
            length=count(masks)
            for i,mark in enumerate(marked):
                both=count(masks&mark)
                hist[i,parity]+=np.bincount(50*both+length,minlength=51*51)
    for (a,b),counts in zip(patterns,hist):
        polynomials=[]
        for h in counts:
            require(int(h.sum())==2**23,"cycle-space count")
            polynomials.append([(k//51,k%51,int(h[k])) for k in map(int,np.flatnonzero(h))])
        # Homogenise to degree 50 using the denominator of each *individual*
        # rational argument, then restore its own denominator before quadrature.
        def value(poly,s):
            den=s.denominator*U0.denominator
            x=s.numerator*U0.denominator
            y=U0.numerator*s.denominator
            return Q(sum(n*x**i*y**j*den**(50-i-j) for i,j,n in poly),den**50)
        lower=0
        for k in range(1,PANELS+1):
            right=k*U0/PANELS
            mid=right-U0/(2*PANELS)
            panel=U0/PANELS*value(polynomials[1],mid)
            panel/=value(polynomials[0],right)+right*value(polynomials[1],right)
            lower+=panel.numerator*UNIT//panel.denominator
        require(lower==table[a,b],"full independent prism integral")
    report("independent cycle-space integral audits",len(patterns))


def audit_walks():
    """Independent coordinate enumeration, and a digitwise exact matrix power."""
    k=10
    groups=[[()]]
    for _ in range(k-1):
        groups.append([t for w in groups[-1] for _,t,is_child in oracle(w,k) if is_child])
    g=Graph(list(map(len,groups)),anchor=5,anchor_batch=7)
    j=Joint(g)
    rank={w:(a,i) for a,group in enumerate(groups) for i,w in enumerate(group)}
    tags=[]
    for a,group in enumerate(groups):
        if not a:
            tags.append(j.tag[0])
            continue
        tags.append(np.concatenate([j.get(a,l,h,f) for l,h,f in g.chunks(a)]))
    def coordinates(w):
        p=[(0,0,0)]
        for d in w:
            p.append(tuple(x+y for x,y in zip(p[-1],ORACLE_STEPS[d])))
        return p
    def physical_tag(p):
        if len(p)==1: return 40
        contacts=sum(distance(x,p[-1])==1 for x in p[:-2])
        t=5
        if len(p)>=4:
            x,v,w,y=p[-4:]
            before=[a-b for a,b in zip(x,v)]
            after=[a-b for a,b in zip(y,w)]
            middle=[a-b for a,b in zip(w,v)]
            axial=sum(abs(sum(a*b for a,b in zip(d,middle))) for d in (before,after))
            t=(2 if before==after else 3 if sum(a*b for a,b in zip(before,after))==0 else 4) if not axial else 2-axial
        return 8*t+contacts
    for w,(a,i) in rank.items():
        require(tags[a][i]==physical_tag(coordinates(w)),"physical diagonal mismatch")
    def adjacency(v):
        z=[np.array([6*int(v[1][0])],np.int32)]
        for a in range(1,k):
            z.append(np.empty(len(v[a]),np.int32))
            for l,h,f in g.chunks(a):
                z[a][l:h]=z[a-1][f]+g.corrections(a,l,h,f,v)
        return z
    rng=np.random.default_rng(1949)
    test=[rng.integers(1,50000,len(words),dtype=np.int32) for words in groups]
    z=adjacency(test)
    for w,(a,i) in rank.items():
        total=0
        for _,t,_ in oracle(w,k):
            b,h=rank[t]
            total+=int(test[b][h])
        require(z[a][i]==total,"independent labelled row")
    x=[np.ones(len(group),np.int32) for group in groups]
    for count in KNOWN:
        x=adjacency(x)
        require(x[0][0]==count,"known SAW counts")
    nmax=6
    direct=[0]*(nmax+1)
    def visit(p,total):
        n=len(p)-1
        direct[n]+=total
        if n==nmax: return
        for step in ORACLE_STEPS:
            y=tuple(a+b for a,b in zip(p[-1],step))
            if y not in p:
                ext=p+[y]
                visit(ext,total*int(FACT[physical_tag(ext)]))
    visit([(0,0,0)],1)
    x=[np.ones(len(group),object) for group in groups]
    for n in range(1,nmax+1):
        values=[v*FACT[c].astype(object) for v,c in zip(x,tags)]
        width=max(int(v.max()).bit_length() for v in values)
        x=[np.zeros(len(v),object) for v in values]
        for shift in range(0,width,16):
            digits=[((v>>shift)&65535).astype(np.int32) for v in values]
            for acc,sums in zip(x,adjacency(digits)):
                acc+=sums.astype(object)*(1<<shift)
        require(x[0][0]==direct[n],"weighted path total")
    report("weighted physical walks through length",nmax,"all rows at memory",k)
class TestWeights:
    def __init__(self,a):
        self.salt = 65537*a

    def __getitem__(self,indices):
        if isinstance(indices,slice):
            indices = np.arange(indices.start,indices.stop,dtype=np.uint64)
        mixed = np.asarray(indices,np.uint64)*2654435761+self.salt
        return (1+mixed%60000).astype(np.uint16)


def deep_audit(g,joint):
    @lru_cache(maxsize=50000)
    def children(w):
        return tuple(d for d,_,keep in oracle(w,18) if keep)

    @lru_cache(maxsize=50000)
    def decode(a,i):
        if not a:
            return ()
        directory = g.offset[a-1]
        block = bisect_right(directory.high,i)-1
        start = 32*block
        relative = i-int(directory.high[block])
        stop = min(start+32,g.sizes[a-1])
        parent = start+bisect_right(directory.span(start,stop-1)-directory.high[block],relative)-1
        base = int(directory.get(parent))
        word = decode(a-1,parent)
        choices = children(word)
        require(int(directory.get(parent+1))-base==len(choices),"deep child count mismatch")
        return word+(choices[i-base],)

    @lru_cache(maxsize=100000)
    def rank(w):
        if not w:
            return 0
        parent = w[:-1]
        return int(g.offset[len(parent)].get(rank(parent)))+children(parent).index(w[-1])

    rng = np.random.default_rng(20261207)
    levels = len(g.sizes)
    sampled = [set() for _ in range(levels)]
    needed = [set() for _ in range(levels)]
    for a in range(1,levels):
        n = g.sizes[a]
        ids = {j for j in (0,1,31,32,8191,8192,n-2,n-1) if 0<=j<n}
        ids.update(map(int,rng.integers(0,n,80 if a>=13 else 8)))
        sampled[a] = ids
        for i in ids:
            word = decode(a,i)
            require(rank(word)==i,"deep index mismatch")
            while word:
                needed[len(word)].add(rank(word))
                word = canonical(word[1:])
    weights = [TestWeights(a) for a in range(levels)]
    prev = {0:6*int(weights[1][0])}
    for a in range(1,levels):
        indices = np.array(sorted(needed[a]),np.int64)
        output = {}
        for lo,hi,f in g.chunks(a):
            left,right = np.searchsorted(indices,[lo,hi])
            for number in indices[left:right]:
                i = int(number)
                w = decode(a,i)
                sf = f[i-lo:i-lo+1]
                require(int(sf[0])==rank(canonical(w[1:])),"deep suffix link mismatch")
                output[i] = prev[int(sf[0])]+int(g.corrections(a,i,i+1,sf,weights)[0])
                if i in sampled[a]:
                    degree=sum(1 for _ in oracle(w,18))
                    shape=finish_shape(*w[-3:]) if len(w)>=3 else 5
                    require(int(joint.get(a,i,i+1,sf)[0])==8*shape+5-degree,
                            "deep diagonal mismatch")
                    expect = sum(int(weights[len(t)][rank(t)]) for _,t,_ in oracle(w,18))
                    require(output[i]==expect,"deep weighted row mismatch")
        require(len(output)==len(indices),"missing deep rows")
        prev = output
    children.cache_clear()
    decode.cache_clear()
    rank.cache_clear()
    report("sampled full graph",sum(map(len,sampled[1:13])),sum(map(len,sampled[13:])))

def audit_packing():
    values=2000+(np.arange(281,dtype=np.int32)*65437)%260144
    packed=QuarterWeights(len(values))
    for lo in range(0,len(values),11):
        hi=min(lo+11,len(values))
        packed[lo:hi]=values[lo:hi]
    ids=np.arange(len(values)-1,-1,-1,dtype=np.int32)
    require(np.array_equal(packed[ids],values[ids]),"indexed 18-bit values")
    require(np.array_equal(packed[2:278],values[2:278]),"sliced 18-bit values")
    require(int(packed[113])==values[113],"scalar 18-bit value")
    rows=PackedRows(len(values))
    samples=(values*7).astype(np.int32)
    rows[0:len(values)]=samples
    require(np.array_equal(rows[ids],samples[ids]),"indexed packed row sums")
    require(np.array_equal(rows[3:177],samples[3:177]),"sliced packed row sums")


def decimal_floor(value,places):
    denominator=10**places
    whole,fraction=divmod(value.numerator*denominator//value.denominator,denominator)
    return f"{whole}.{fraction:0{places}d}"


def verify_local():
    baseline, strengthened = prism_table()
    require(len(baseline) == len(strengthened) == 1024, "incomplete mask table")
    audit_integrals(baseline)
    allocation(baseline)
    delta = min(strengthened[h]-baseline[h] for h in baseline)
    require(delta > 0, "no uniform local improvement")
    report("certified minimum prism gain in units of 1e-12", delta,
           "full occupancy", strengthened[31,31]-baseline[31,31], "gadgets", GADGETS)
    return baseline, delta

def endpoint(delta):
    gamma = Q(GAIN+delta,UNIT)
    u = (1+gamma+gamma**2/2+gamma**3/6)/Q(CAP_NUM,GRID)
    require(0<U0<=u<1,"prism reference coverage")
    report("fixed Lambda",str(Q(CAP_NUM,GRID)),"u prime",str(u),"effective gamma",str(gamma))
    partial = sum(u**(2*k+1)/(2*k+1) for k in range(12))
    lo = decimal_floor(partial,10)
    require(Q(lo)>Q("0.2167123387"),"endpoint comparison")
    return lo

def run_lower():
    require(0<TH<UNIT and GAIN>0,"exponential bounds require positive charges")
    require(int(FACT.max())<=11000000 and min(OMEGA)>0,"price range")
    table,delta=verify_local()
    report("reference",str(U0),"axial-only and fully marked integral numerators",
           table[16,16],table[31,31])
    audit_packing()
    audit_walks()
    graph=Graph(FULL)
    weights=construct(graph)
    joint=Joint(graph)
    deep_audit(graph,joint)
    for i in range(9):
        joint_pass(graph,joint,weights,fine=i>=6,scale=4 if i==6 else 1)
        report("weighted power",i+1)
    for layer in weights:
        layer.low.flags.writeable=False
        layer.top.flags.writeable=False
    cap=joint_pass(graph,joint,weights,True)
    require(cap<=CAP_NUM,"fixed transfer bound")
    lo=endpoint(delta)
    rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    report("peak RSS bytes",rss if sys.platform=="darwin" else rss*1024,
           "CPU seconds",round(time.process_time(),2))
    return lo



if __name__ == "__main__":
    lo=run_lower()
    print(json.dumps({"interval":[lo,"0.2528"]}))
