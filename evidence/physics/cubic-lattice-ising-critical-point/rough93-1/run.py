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
from mpmath import iv
import zlib
import base64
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

LADDER_DEPTH = 4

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

def prism_table(panels=PANELS):
    orbit = prism_orbits()
    reps = sorted(set(orbit.values()))
    require(len(reps)==123,"prism symmetry count")
    q = 2*panels*U0.denominator
    u = 2*panels*U0.numerator
    sample = [i*U0.numerator for i in range(2*panels+1)]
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
    _, finer = prism_table(panels=2*PANELS)
    require(finer.keys()==strengthened.keys(), "finer panel mask coverage")
    strengthened = {k:max(v,finer[k]) for k,v in strengthened.items()}
    require(len(baseline) == len(strengthened) == 1024, "incomplete mask table")
    audit_integrals(baseline)
    allocation(baseline)
    delta = min(strengthened[h]-baseline[h] for h in baseline)
    require(delta > 0, "no uniform local improvement")
    report("certified minimum prism gain in units of 1e-12", delta,
           "full occupancy", strengthened[31,31]-baseline[31,31], "gadgets", GADGETS)
    return baseline, delta

def endpoint(delta, cap):
    gamma = Q(GAIN+delta,UNIT)
    exp_lower = term = Q(1)
    for k in range(1, 9):
        term *= gamma / k
        exp_lower += term
    u = exp_lower / Q(cap, GRID)
    require(0<U0<=u<1,"prism reference coverage")
    report("fixed Lambda",str(Q(cap,GRID)),"u prime",str(u),"effective gamma",str(gamma))
    partial = sum(u**(2*k+1)/(2*k+1) for k in range(12))
    lo = decimal_floor(partial,12)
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
    lo=endpoint(delta,cap)
    rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    report("peak RSS bytes",rss if sys.platform=="darwin" else rss*1024,
           "CPU seconds",round(time.process_time(),2))
    return lo

# Upper bound based on laurilehtinen, PR #230176 (Apache-2.0).
# The signed midpoint rule and refined coupling are described in README.md.

CERT_ZLIB_B64 = """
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
"""

COORDS = (
    (0, 0, 0), (1, 0, 0),
    (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
    (2, 0, 0), (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1),
)
D_KEYS = ((0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (1, 1, 1))
D4_PERMS = (
    (0, 1, 2, 3, 4), (0, 2, 1, 3, 4), (0, 1, 2, 4, 3), (0, 2, 1, 4, 3),
    (0, 3, 4, 1, 2), (0, 4, 3, 1, 2), (0, 3, 4, 2, 1), (0, 4, 3, 2, 1),
)
OH_OPS = tuple(
    (perm, (sx, sy, sz))
    for perm in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))
    for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)
)


# ---------------------------------------------------------------------------
# Outward-rounded float64 interval arithmetic (strict IEEE-754 nextafter)
# ---------------------------------------------------------------------------
def iv_to_f64_pair(x):
    """Outwardly convert mpmath.iv interval x to a rigorous (lo, hi) float64 pair."""
    lo = float(x.a)
    if iv.mpf(lo) > x.a:
        lo = float(np.nextafter(lo, -np.inf))
    hi = float(x.b)
    if iv.mpf(hi) < x.b:
        hi = float(np.nextafter(hi, np.inf))
    return lo, hi


def f_add(a, b):
    return (np.nextafter(a[0] + b[0], -np.inf), np.nextafter(a[1] + b[1], np.inf))


def f_sub(a, b):
    return (np.nextafter(a[0] - b[1], -np.inf), np.nextafter(a[1] - b[0], np.inf))


def f_neg(a):
    return (-a[1], -a[0])


def f_scale(a, c_iv):
    p1 = a[0] * c_iv[0]; p2 = a[0] * c_iv[1]
    p3 = a[1] * c_iv[0]; p4 = a[1] * c_iv[1]
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return (np.nextafter(lo, -np.inf), np.nextafter(hi, np.inf))


def f_mul(a, b):
    p1 = a[0] * b[0]; p2 = a[0] * b[1]
    p3 = a[1] * b[0]; p4 = a[1] * b[1]
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return (np.nextafter(lo, -np.inf), np.nextafter(hi, np.inf))


def f_sqr(a):
    p0 = a[0] * a[0]; p1 = a[1] * a[1]
    hi = np.nextafter(np.maximum(p0, p1), np.inf)
    lo = np.where((a[0] <= 0.0) & (a[1] >= 0.0), 0.0, np.nextafter(np.minimum(p0, p1), -np.inf))
    return (lo, hi)


def f_inv(a):
    assert np.all((a[0] > 0.0) | (a[1] < 0.0)), "Division by interval containing zero!"
    return (np.nextafter(1.0 / a[1], -np.inf), np.nextafter(1.0 / a[0], np.inf))


def f_abs_hi(a):
    return np.maximum(np.abs(a[0]), np.abs(a[1]))


def sum_intervals_mpiv(w_arr, lo_arr, hi_arr):
    """Rigorous mpmath.iv sum of w_arr[i] * [lo_arr[i], hi_arr[i]] via outward-padded chunks."""
    if len(w_arr) == 0:
        return iv.mpf(0)
    p_lo = np.nextafter(w_arr * lo_arr, -np.inf)
    p_hi = np.nextafter(w_arr * hi_arr, np.inf)
    u_pad = 1e-13  # strictly exceeds 256 * 2^-52 = 5.68e-14
    total_lo = iv.mpf(0)
    total_hi = iv.mpf(0)
    n = len(p_lo)
    for st in range(0, n, 256):
        ed = min(st + 256, n)
        c_lo = p_lo[st:ed]; c_hi = p_hi[st:ed]
        s_lo = float(np.sum(c_lo)); abs_lo = float(np.sum(np.abs(c_lo)))
        s_hi = float(np.sum(c_hi)); abs_hi = float(np.sum(np.abs(c_hi)))
        total_lo += iv.mpf(s_lo) - iv.mpf(u_pad) * iv.mpf(abs_lo)
        total_hi += iv.mpf(s_hi) + iv.mpf(u_pad) * iv.mpf(abs_hi)
    return iv.mpf([total_lo.a, total_hi.b])


def iv_tanh(x):
    """Exact monotone single-occurrence enclosure of tanh(x) = 1 - 2 / (exp(2x) + 1)."""
    return iv.mpf(1) - iv.mpf(2) / (iv.exp(iv.mpf(2) * x) + iv.mpf(1))


# ---------------------------------------------------------------------------
# Exact Watson's Integral W = (1/pi^3) int_{[0,pi]^3} 1/(3-cos k1-cos k2-cos k3) dk
# ---------------------------------------------------------------------------
def compute_watson_iv():
    """30-digit mpmath.iv enclosure of Watson's integral via Watson (1939) AGM identity:
        W = (18 + 12*sqrt(2) - 10*sqrt(3) - 7*sqrt(6)) / AGM(1, sqrt(1 - k_3^2))^2,
        k_3 = (2 - sqrt(3)) * (sqrt(3) - sqrt(2)).
    By AM-GM, 0 < b_n <= AGM(a_0, b_0) <= a_n for every step n.
    """
    s2 = iv.sqrt(iv.mpf(2))
    s3 = iv.sqrt(iv.mpf(3))
    s6 = iv.sqrt(iv.mpf(6))
    k3 = (iv.mpf(2) - s3) * (s3 - s2)
    a = iv.mpf(1)
    b = iv.sqrt(iv.mpf(1) - k3 * k3)
    for _ in range(8):
        an = (a + b) / iv.mpf(2)
        bn = iv.sqrt(a * b)
        a, b = an, bn
    assert b.a > 0 and b.a <= a.b
    agm_encl = iv.mpf([b.a, a.b])
    num = iv.mpf(18) + iv.mpf(12) * s2 - iv.mpf(10) * s3 - iv.mpf(7) * s6
    return num / (agm_encl * agm_encl)


# ---------------------------------------------------------------------------
# Exact 1D trig tables via 30-digit mpmath.iv (ZERO trust in C libm!)
# ---------------------------------------------------------------------------
def build_1d_tables(N):
    pi_iv = iv.pi
    h_iv = pi_iv / iv.mpf(N)
    keys = ("c1", "s1", "c2", "s2", "c3", "s3", "u1", "mc1", "mc2", "mc3")
    tbl = {k: (np.empty(N, dtype=np.float64), np.empty(N, dtype=np.float64)) for k in keys}
    for i in range(N):
        k_lo = (iv.mpf(i) * pi_iv) / iv.mpf(N)
        k_hi = (iv.mpf(i + 1) * pi_iv) / iv.mpf(N)
        k_iv = iv.mpf([k_lo.a, k_hi.b])
        m_iv = (iv.mpf(2 * i + 1) * pi_iv) / iv.mpf(2 * N)
        vals = {
            "c1": iv.cos(k_iv), "s1": iv.sin(k_iv),
            "c2": iv.cos(iv.mpf(2) * k_iv), "s2": iv.sin(iv.mpf(2) * k_iv),
            "c3": iv.cos(iv.mpf(3) * k_iv), "s3": iv.sin(iv.mpf(3) * k_iv),
            "u1": iv.mpf(2) * (iv.sin(k_iv / iv.mpf(2)) ** 2),
            "mc1": iv.cos(m_iv), "mc2": iv.cos(iv.mpf(2) * m_iv), "mc3": iv.cos(iv.mpf(3) * m_iv),
        }
        for k, v in vals.items():
            tbl[k][0][i], tbl[k][1][i] = iv_to_f64_pair(v)
    delta_iv = iv_to_f64_pair(h_iv / iv.mpf(2))
    return tbl, delta_iv


def eval_phi_val(c1, c2, c3, lam0_iv, lamd_iv):
    third = iv_to_f64_pair(iv.mpf(1) / iv.mpf(3))
    sixth = iv_to_f64_pair(iv.mpf(1) / iv.mpf(6))
    c0, c1_, c2_ = c1
    c20, c21, c22 = c2
    c30, c31, c32 = c3
    s = f_add(f_add(c0, c1_), c2_)
    F0 = f_scale(s, third)
    F1 = f_scale(f_add(f_add(c20, c21), c22), third)
    F2 = f_scale(f_add(f_add(c30, c31), c32), third)
    F3 = f_scale(f_add(f_add(f_mul(c0, c1_), f_mul(c1_, c2_)), f_mul(c2_, c0)), third)
    F4 = f_scale(f_add(f_add(f_mul(c20, f_add(c1_, c2_)),
                             f_mul(c21, f_add(c0, c2_))),
                       f_mul(c22, f_add(c0, c1_))), sixth)
    F5 = f_mul(f_mul(c0, c1_), c2_)
    ones = np.ones_like(c0[0])
    phi = (ones * lam0_iv[0], ones * lam0_iv[1])
    for Fv, lv in zip((F0, F1, F2, F3, F4, F5), lamd_iv):
        phi = f_add(phi, f_scale(Fv, lv))
    return phi, s


def eval_phi_derivs(c1, s1, c2, s2, c3, s3, lamd_iv):
    third = iv_to_f64_pair(iv.mpf(1) / iv.mpf(3))
    twothird = iv_to_f64_pair(iv.mpf(2) / iv.mpf(3))
    fourthird = iv_to_f64_pair(iv.mpf(4) / iv.mpf(3))
    sixth = iv_to_f64_pair(iv.mpf(1) / iv.mpf(6))
    l0, l1, l2, l3, l4, l5 = lamd_iv

    grad, hdiag = [], []
    for a in range(3):
        b, c = (a + 1) % 3, (a + 2) % 3
        cb_cc = f_add(c1[b], c1[c])
        c2b_c2c = f_add(c2[b], c2[c])
        ga = f_scale(f_neg(s1[a]), f_mul(l0, third))
        ga = f_add(ga, f_scale(f_neg(s2[a]), f_mul(l1, twothird)))
        ga = f_add(ga, f_scale(f_neg(s3[a]), l2))
        ga = f_add(ga, f_scale(f_neg(f_mul(s1[a], cb_cc)), f_mul(l3, third)))
        t4 = f_add(f_scale(f_mul(s2[a], cb_cc), (2.0, 2.0)), f_mul(s1[a], c2b_c2c))
        ga = f_add(ga, f_scale(f_neg(t4), f_mul(l4, sixth)))
        ga = f_add(ga, f_scale(f_neg(f_mul(s1[a], f_mul(c1[b], c1[c]))), l5))
        grad.append(ga)

        da = f_scale(f_neg(c1[a]), f_mul(l0, third))
        da = f_add(da, f_scale(f_neg(c2[a]), f_mul(l1, fourthird)))
        da = f_add(da, f_scale(f_neg(c3[a]), f_mul(l2, (3.0, 3.0))))
        da = f_add(da, f_scale(f_neg(f_mul(c1[a], cb_cc)), f_mul(l3, third)))
        t4d = f_add(f_scale(f_mul(c2[a], cb_cc), (4.0, 4.0)), f_mul(c1[a], c2b_c2c))
        da = f_add(da, f_scale(f_neg(t4d), f_mul(l4, sixth)))
        da = f_add(da, f_scale(f_neg(f_mul(c1[a], f_mul(c1[b], c1[c]))), l5))
        hdiag.append(da)

    return grad, hdiag


def midpoint_correction(delta_iv, hdiag):
    """Enclose average(f) - f(center) by successive one-dimensional midpoints."""
    coefficient = f_mul(f_sqr(delta_iv), iv_to_f64_pair(iv.mpf(1) / 6))
    return f_mul(coefficient, f_add(f_add(hdiag[0], hdiag[1]), hdiag[2]))


def product_hess_diag(A, Ag, Ad, B, Bg, Bd):
    hdiag = []
    for a in range(3):
        t = f_add(f_mul(Ad[a], B), f_mul(A, Bd[a]))
        t = f_add(t, f_scale(f_mul(Ag[a], Bg[a]), (2.0, 2.0)))
        hdiag.append(t)
    return hdiag


def chain_1d_hess(u1, u2, c1, s1):
    g = [f_neg(f_mul(u1, s1[a])) for a in range(3)]
    hd = [f_add(f_neg(f_mul(u1, c1[a])), f_mul(u2, f_sqr(s1[a]))) for a in range(3)]
    return g, hd


def compute_bz_integrals_iv(lam0_q, lamd_q, rho_q, W_iv, N0=32, max_lvl=4, batch_size=32768):
    """100% rigorous continuous 3D Brillouin-zone enclosures for (I_minus, J0, J1)."""
    lam0_iv = iv_to_f64_pair(lam0_q)
    lamd_iv = [iv_to_f64_pair(x) for x in lamd_q]
    rho_iv = iv_to_f64_pair(rho_q)
    two_rho = f_scale(rho_iv, (2.0, 2.0))
    four_rho = f_scale(rho_iv, (4.0, 4.0))
    m8_rho = f_scale(rho_iv, (-8.0, -8.0))
    m8_rho2 = f_scale(f_sqr(rho_iv), (-8.0, -8.0))

    tables, deltas = {}, {}
    for lvl in range(max_lvl + 1):
        tables[lvl], deltas[lvl] = build_1d_tables(N0 * (1 << lvl))

    # Symmetry-reduced initial grid 0 <= i <= j <= l < N0
    ii, jj, ll, ww = [], [], [], []
    inv_vol0 = 1.0 / (N0 ** 3)  # exact dyadic float64 (N0 is a power of two)
    for i in range(N0):
        for j in range(i, N0):
            for l in range(j, N0):
                mult = 1 if (i == j == l) else (3 if (i == j or j == l) else 6)
                ii.append(i); jj.append(j); ll.append(l); ww.append(mult * inv_vol0)
    boxes = (
        np.array(ii, dtype=np.int32),
        np.array(jj, dtype=np.int32),
        np.array(ll, dtype=np.int32),
        np.array(ww, dtype=np.float64),
    )

    R_iv_acc = iv.mpf(0)
    J0_iv_acc = iv.mpf(0)
    J1_iv_acc = iv.mpf(0)
    total_leaves = 0
    vol_int = 0  # exact integer volume in units of 1 / (N0 * 2^max_lvl)^3

    for lvl in range(max_lvl + 1):
        all_bi, all_bj, all_bl, all_bw = boxes
        n_lvl = len(all_bi)
        if n_lvl == 0:
            break
        tbl = tables[lvl]
        delta = deltas[lvl]
        unit_scale = (N0 * (1 << max_lvl)) ** 3
        next_i, next_j, next_l, next_w = [], [], [], []

        for b_start in range(0, n_lvl, batch_size):
            b_end = min(b_start + batch_size, n_lvl)
            bi = all_bi[b_start:b_end]
            bj = all_bj[b_start:b_end]
            bl = all_bl[b_start:b_end]
            bw = all_bw[b_start:b_end]

            def grab(name):
                arr0, arr1 = tbl[name]
                return ((arr0[bi], arr1[bi]), (arr0[bj], arr1[bj]), (arr0[bl], arr1[bl]))

            c1 = grab("c1"); s1 = grab("s1")
            c2 = grab("c2"); s2 = grab("s2")
            c3 = grab("c3"); s3 = grab("s3")
            u1 = grab("u1")
            mc1 = grab("mc1"); mc2 = grab("mc2"); mc3 = grab("mc3")

            phi0, s_iv = eval_phi_val(c1, c2, c3, lam0_iv, lamd_iv)
            m_phi, m_s = eval_phi_val(mc1, mc2, mc3, lam0_iv, lamd_iv)
            pg, pd = eval_phi_derivs(c1, s1, c2, s2, c3, s3, lamd_iv)

            # Exact 1st-order mean-value enclosure for Phi(B): Phi(m) +/- delta * sum_a sup_B |d_a Phi|
            gsum = np.nextafter(np.nextafter(f_abs_hi(pg[0]) + f_abs_hi(pg[1]), np.inf) + f_abs_hi(pg[2]), np.inf)
            rad_phi = np.nextafter(delta[1] * gsum, np.inf)
            phi_mv = (np.nextafter(m_phi[0] - rad_phi, -np.inf), np.nextafter(m_phi[1] + rad_phi, np.inf))
            phi = (np.maximum(phi0[0], phi_mv[0]), np.minimum(phi0[1], phi_mv[1]))
            assert np.all(phi[0] <= phi[1]), "Empty intersected Phi interval!"

            eps_iv = f_add(f_add(u1[0], u1[1]), u1[2])
            m_eps = f_sub((3.0, 3.0), m_s)

            is_origin = (bi == 0) & (bj == 0) & (bl == 0)
            is_neg = (~is_origin) & (phi[1] <= 0.0)
            is_pos = (~is_origin) & (phi[0] >= 0.0)
            is_strad = (~is_origin) & (~is_neg) & (~is_pos)

            # 1. Origin box [0, h]^3: exact non-singular analytic enclosure
            if np.any(is_origin):
                idx_o = np.where(is_origin)[0]
                assert len(idx_o) == 1
                o0 = int(idx_o[0])
                assert phi[1][o0] <= 0.0
                umax = iv.mpf(float(u1[0][1][o0]))
                assert umax.b < 1
                r_bounds = [
                    iv.mpf(1) / iv.mpf(3),
                    iv.mpf([(iv.mpf(4)/3 - (iv.mpf(2)/3)*umax).a, (iv.mpf(4)/3).b]),
                    iv.mpf([(iv.mpf(3) - iv.mpf(4)*umax).a, iv.mpf(3).b]),
                    iv.mpf([(iv.mpf(2)/3 - (iv.mpf(1)/3)*umax).a, (iv.mpf(2)/3).b]),
                    iv.mpf([(iv.mpf(5)/3 - iv.mpf(2)*umax).a, (iv.mpf(5)/3).b]),
                    iv.mpf([(iv.mpf(1) - umax).a, iv.mpf(1).b]),
                ]
                r_orig = iv.mpf(0)
                for lq, rb in zip(lamd_q, r_bounds):
                    r_orig += lq * rb
                R_iv_acc += iv.mpf(float(bw[o0])) * r_orig
                total_leaves += 1
                vol_int += int(round(float(bw[o0]) * unit_scale))

            def push_subdivide_idx(idx_arr):
                if len(idx_arr) == 0:
                    return
                ci, cj, cl, cw = bi[idx_arr], bj[idx_arr], bl[idx_arr], bw[idx_arr] * 0.125
                for di in (0, 1):
                    for dj in (0, 1):
                        for dl in (0, 1):
                            next_i.append(2 * ci + di)
                            next_j.append(2 * cj + dj)
                            next_l.append(2 * cl + dl)
                            next_w.append(cw)

            # 2. Purely Negative boxes (Phi <= 0)
            if np.any(is_neg):
                idx = np.where(is_neg)[0]
                def sub3(t): return tuple((x[0][idx], x[1][idx]) for x in t)
                c1s, s1s = sub3(c1), sub3(s1)
                pgs, pds = sub3(pg), sub3(pd)
                phi_s = (phi[0][idx], phi[1][idx])
                mphi_s = (m_phi[0][idx], m_phi[1][idx])
                eps_s = (eps_iv[0][idx], eps_iv[1][idx])
                meps_s = (m_eps[0][idx], m_eps[1][idx])
                w_s = bw[idx]

                A_s = f_sub((-1.0, -1.0), phi_s)
                B_s = f_inv(eps_s)
                R0_s = f_mul(A_s, B_s)
                mR_s = f_mul(f_sub((-1.0, -1.0), mphi_s), f_inv(meps_s))
                Ag, Ad = [f_neg(x) for x in pgs], [f_neg(x) for x in pds]
                B2 = f_sqr(B_s); B3 = f_mul(B2, B_s)
                Bg, Bd = chain_1d_hess(B2, f_scale(B3, (2.0, 2.0)), c1s, s1s)
                R_hd = product_hess_diag(A_s, Ag, Ad, B_s, Bg, Bd)
                avg_R = f_add(mR_s, midpoint_correction(delta, R_hd))
                R_lo = np.maximum(R0_s[0], avg_R[0])
                R_hi = np.minimum(R0_s[1], avg_R[1])
                assert np.all(R_lo <= R_hi)

                bad = (w_s * (R_hi - R_lo) > 2e-11) if lvl < max_lvl else np.zeros(len(idx), dtype=bool)
                if np.any(bad):
                    push_subdivide_idx(idx[bad])
                ok = ~bad
                if np.any(ok):
                    R_iv_acc += sum_intervals_mpiv(w_s[ok], R_lo[ok], R_hi[ok])
                    total_leaves += int(np.sum(ok))
                    vol_int += int(round(float(np.sum(w_s[ok])) * unit_scale))

            # 3. Purely Positive boxes (Phi >= 0)
            if np.any(is_pos):
                idx = np.where(is_pos)[0]
                def sub3(t): return tuple((x[0][idx], x[1][idx]) for x in t)
                c1s, s1s = sub3(c1), sub3(s1)
                pgs, pds = sub3(pg), sub3(pd)
                phi_s = (phi[0][idx], phi[1][idx])
                mphi_s = (m_phi[0][idx], m_phi[1][idx])
                s_s = (s_iv[0][idx], s_iv[1][idx])
                ms_s = (m_s[0][idx], m_s[1][idx])
                eps_s = (eps_iv[0][idx], eps_iv[1][idx])
                meps_s = (m_eps[0][idx], m_eps[1][idx])
                w_s = bw[idx]

                B_s = f_inv(eps_s); B2 = f_sqr(B_s); B3 = f_mul(B2, B_s)
                R0_s = f_neg(B_s); mR_s = f_neg(f_inv(meps_s))
                Bg, Bd = chain_1d_hess(B2, f_scale(B3, (2.0, 2.0)), c1s, s1s)
                avg_R = f_add(mR_s, midpoint_correction(delta, [f_neg(x) for x in Bd]))
                R_lo = np.maximum(R0_s[0], avg_R[0])
                R_hi = np.minimum(R0_s[1], avg_R[1])

                D_s = f_add((1.0, 1.0), f_scale(s_s, two_rho))
                invD = f_inv(D_s); invD2 = f_sqr(invD); invD3 = f_mul(invD2, invD); invD4 = f_sqr(invD2)
                mD = f_add((1.0, 1.0), f_scale(ms_s, two_rho))
                minvD2 = f_sqr(f_inv(mD))

                g_s = f_mul(f_add((1.0, 1.0), f_scale(s_s, four_rho)), invD2)
                mg_s = f_mul(f_add((1.0, 1.0), f_scale(ms_s, four_rho)), minvD2)
                g1_s = f_mul(f_scale(s_s, m8_rho2), invD3)
                g2_s = f_mul(f_scale(f_sub((1.0, 1.0), f_scale(s_s, four_rho)), m8_rho2), invD4)

                q_s = f_mul(s_s, invD2)
                mq_s = f_mul(ms_s, minvD2)
                q1_s = f_mul(f_sub((1.0, 1.0), f_scale(s_s, two_rho)), invD3)
                q2_s = f_mul(f_scale(f_sub((1.0, 1.0), f_scale(s_s, rho_iv)), m8_rho), invD4)

                gg, gd = chain_1d_hess(g1_s, g2_s, c1s, s1s)
                qg, qd = chain_1d_hess(q1_s, q2_s, c1s, s1s)

                f0_0 = f_mul(phi_s, g_s); mf0 = f_mul(mphi_s, mg_s)
                f0_hd = product_hess_diag(phi_s, pgs, pds, g_s, gg, gd)
                avg_f0 = f_add(mf0, midpoint_correction(delta, f0_hd))
                f0_lo = np.maximum(f0_0[0], avg_f0[0])
                f0_hi = np.minimum(f0_0[1], avg_f0[1])

                f1_0 = f_mul(phi_s, q_s); mf1 = f_mul(mphi_s, mq_s)
                f1_hd = product_hess_diag(phi_s, pgs, pds, q_s, qg, qd)
                avg_f1 = f_add(mf1, midpoint_correction(delta, f1_hd))
                f1_lo = np.maximum(f1_0[0], avg_f1[0])
                f1_hi = np.minimum(f1_0[1], avg_f1[1])

                assert np.all(R_lo <= R_hi) and np.all(f0_lo <= f0_hi) and np.all(f1_lo <= f1_hi)
                w_err = w_s * np.maximum(R_hi - R_lo, np.maximum(f0_hi - f0_lo, f1_hi - f1_lo))
                bad = (w_err > 2e-11) if lvl < max_lvl else np.zeros(len(idx), dtype=bool)
                if np.any(bad):
                    push_subdivide_idx(idx[bad])
                ok = ~bad
                if np.any(ok):
                    R_iv_acc += sum_intervals_mpiv(w_s[ok], R_lo[ok], R_hi[ok])
                    J0_iv_acc += sum_intervals_mpiv(w_s[ok], f0_lo[ok], f0_hi[ok])
                    J1_iv_acc += sum_intervals_mpiv(w_s[ok], f1_lo[ok], f1_hi[ok])
                    total_leaves += int(np.sum(ok))
                    vol_int += int(round(float(np.sum(w_s[ok])) * unit_scale))

            # 4. Straddling boxes (Phi_lo < 0 < Phi_hi)
            if np.any(is_strad):
                idx = np.where(is_strad)[0]
                if lvl < max_lvl:
                    push_subdivide_idx(idx)
                else:
                    phi_s = (phi[0][idx], phi[1][idx])
                    s_s = (s_iv[0][idx], s_iv[1][idx])
                    eps_s = (eps_iv[0][idx], eps_iv[1][idx])
                    w_s = bw[idx]

                    neg_phi = (np.zeros_like(phi_s[0]), np.maximum(-phi_s[0], 0.0))
                    pos_phi = (np.zeros_like(phi_s[0]), np.maximum(phi_s[1], 0.0))
                    R_s = f_mul(f_add(neg_phi, (-1.0, -1.0)), f_inv(eps_s))
                    D_s = f_add((1.0, 1.0), f_scale(s_s, two_rho))
                    invD2 = f_sqr(f_inv(D_s))
                    g_s = f_mul(f_add((1.0, 1.0), f_scale(s_s, four_rho)), invD2)
                    q_s = f_mul(s_s, invD2)
                    f0_s = f_mul(pos_phi, g_s)
                    f1_s = f_mul(pos_phi, q_s)
                    R_iv_acc += sum_intervals_mpiv(w_s, R_s[0], R_s[1])
                    J0_iv_acc += sum_intervals_mpiv(w_s, f0_s[0], f0_s[1])
                    J1_iv_acc += sum_intervals_mpiv(w_s, f1_s[0], f1_s[1])
                    total_leaves += len(idx)
                    vol_int += int(round(float(np.sum(w_s)) * unit_scale))

        if next_i:
            boxes = (np.concatenate(next_i), np.concatenate(next_j),
                     np.concatenate(next_l), np.concatenate(next_w))
        else:
            boxes = (np.array([], dtype=np.int32),) * 3 + (np.array([], dtype=np.float64),)

    assert vol_int == (N0 * (1 << max_lvl)) ** 3, f"Volume mismatch: {vol_int} != {(N0*(1<<max_lvl))**3}"
    I_minus_iv = W_iv + R_iv_acc
    print(f"BZ quadrature complete ({total_leaves} leaves, max_lvl={max_lvl}):", file=sys.stderr)
    print(f"  W       = [{iv.nstr(W_iv.a, 14)}, {iv.nstr(W_iv.b, 14)}] (w={float(W_iv.delta):.2e})", file=sys.stderr)
    print(f"  I_minus = [{iv.nstr(I_minus_iv.a, 10)}, {iv.nstr(I_minus_iv.b, 10)}] (w={float(I_minus_iv.delta):.2e})", file=sys.stderr)
    print(f"  J0      = [{iv.nstr(J0_iv_acc.a, 10)}, {iv.nstr(J0_iv_acc.b, 10)}] (w={float(J0_iv_acc.delta):.2e})", file=sys.stderr)
    print(f"  J1      = [{iv.nstr(J1_iv_acc.a, 10)}, {iv.nstr(J1_iv_acc.b, 10)}] (w={float(J1_iv_acc.delta):.2e})", file=sys.stderr)
    return I_minus_iv, J0_iv_acc, J1_iv_acc


# ---------------------------------------------------------------------------
# Exact 68-orbit C12 verification in 30-digit mpmath.iv
# ---------------------------------------------------------------------------
def canonical_10(m):
    best = 1024
    spin_bits = [(m >> i) & 1 for i in range(10)]
    for perm in D4_PERMS:
        for sw in (0, 1):
            for fl in (0, 1):
                nb = [0] * 10
                for j in range(5):
                    lv = spin_bits[perm[j]] ^ fl
                    rv = spin_bits[5 + perm[j]] ^ fl
                    if sw:
                        nb[j], nb[5 + j] = rv, lv
                    else:
                        nb[j], nb[5 + j] = lv, rv
                code = sum(nb[i] << i for i in range(10))
                if code < best:
                    best = code
    return best


def verify_congruent_4(sub0, sub1):
    ref = sorted(COORDS[i] for i in sub0)
    pts = [COORDS[i] for i in sub1]
    for perm, sg in OH_OPS:
        tr = sorted(tuple(p[perm[a]] * sg[a] for a in range(3)) for p in pts)
        t = tuple(ref[0][a] - tr[0][a] for a in range(3))
        if all(tuple(tr[j][a] + t[a] for a in range(3)) == ref[j] for j in range(4)):
            return True
    return False



cert = json.loads(zlib.decompress(base64.b64decode(CERT_ZLIB_B64)))

states = np.arange(4096)
shell = states >> 2
center_l = (states >> 1) & 1
center_r = states & 1
spin_bits = np.column_stack([center_l, center_r] + [(shell >> j) & 1 for j in range(10)])
spin = 2 * spin_bits - 1
hs_l = spin[:, 2:7].sum(axis=1) + spin[:, 1]
hs_r = spin[:, 7:12].sum(axis=1) + spin[:, 0]
exponent = (spin[:, 0] * hs_l + spin[:, 1] * (hs_r - spin[:, 0]) + 11) // 2
cross = np.sum(spin[:, 3:7] * spin[:, 8:12], axis=1)[::4] // 2
spatial = np.array(COORDS)
buckets = {}
orb = np.repeat([buckets.setdefault(canonical_10(m), len(buckets))
                 for m in range(1024)], 4)
count = np.bincount(orb[::4])
n = len(count)
assert n == 68

prs = {
    ("b", 0): (64, center_l | ((shell & 31) << 1),
                   center_r | (((shell >> 5) & 31) << 1), np.ones(4096, dtype=bool)),
    ("c", 0): (32, shell & 31, (shell >> 5) & 31, (states % 4 == 0)),
}
for which in ("d", "y"):
    l, r = spin_bits[:, 2], spin_bits[:, 7]
    if which == "d":
        flags = (center_r << 2) | (l << 1) | r
        a = spin_bits[:, 3] | (spin_bits[:, 6] << 1) | (spin_bits[:, 8] << 2) | (spin_bits[:, 11] << 3)
        b = spin_bits[:, 5] | (spin_bits[:, 4] << 1) | (spin_bits[:, 10] << 2) | (spin_bits[:, 9] << 3)
        dim, f_max = 16, 8
    else:
        flags = ((center_r << 6) | (l << 5) | (spin_bits[:, 5] << 4) | (spin_bits[:, 6] << 3)
                 | (r << 2) | (spin_bits[:, 10] << 1) | spin_bits[:, 11])
        a = spin_bits[:, 3] | (spin_bits[:, 8] << 1)
        b = spin_bits[:, 4] | (spin_bits[:, 9] << 1)
        dim, f_max = 4, 128
    for f in range(f_max):
        prs[which, f] = (dim, a, b, (flags == f) & (center_l == 1))

# Exact replay of the cut-shell and four-channel residual witness.
def refined_main(witness):
    iv.dps = 30
    K = Fraction(witness["K"])
    x = iv.exp(2 * iv.mpf(K.numerator) / K.denominator)
    parameter = cert["rho_num"], cert["rho_den"]
    rho = iv.mpf(parameter[0]) / parameter[1]
    lam0 = iv.mpf(cert["lam0"]) / cert["scale_L"]
    lamd = [iv.mpf(z) / cert["scale_L"] for z in cert["lam_d"]]
    assert cert["lam0"] + sum(cert["lam_d"]) == -cert["scale_L"]
    assert abs(Fraction(*parameter)) < Fraction(1, 6)
    pair = [tuple(sorted(row["p0"])) for row in cert["ti2"]]
    for d, (u, v) in zip(D_KEYS, pair):
        assert tuple(sorted(np.abs(spatial[u] - spatial[v]))) == d
    Iminus, J0, J1 = compute_bz_integrals_iv(
        lam0, lamd, rho, compute_watson_iv(), N0=64, max_lvl=5)

    # Normalize the positive objective weights exactly to a convex mixture.
    simplex = sum(q for row, q in witness["ub"] if row[0] == "obj")
    assert type(simplex) is int and simplex > 0
    vector_scale = 10**9
    linear = np.zeros(4096, dtype=object)
    Q = {}
    energy = []
    us = []
    for descr, w in witness["ub"]:
        assert type(w) is int and w > 0
        if descr[0] == "obj":
            _, u = descr
            assert len(u) == 4 and all(type(uj) is int for uj in u)
            us.append(([iv.mpf(uj) / vector_scale for uj in u], iv.mpf(w) / simplex))
        elif descr[0] == "rp":
            _, which, flag, v = descr
            dim, a, b, allowed = prs[which, flag]
            assert len(v) == dim and all(type(vj) is int for vj in v)
            M = Q.setdefault((which, flag), np.zeros((dim, dim), dtype=object))
            M += w * np.outer(np.asarray(v, dtype=object), np.asarray(v, dtype=object))
        elif descr[0] == "gks":
            _, sub = descr
            assert sub == sorted(set(sub)) and all(0 <= j < 12 for j in sub)
            assert len(sub) % 2 == 0
            linear -= w * np.prod(spin[:, sub], axis=1)
        elif descr[0] == "energy":
            _, i, j, sign, power = descr
            assert 0 <= i < j < 4096 and sign in (-1, 1)
            changed = np.flatnonzero(spin[i] != spin[j])
            assert changed.size == 1
            z = changed[0]
            assert z >= 2 and spin[i, z] == -1 and spin[j, z] == 1
            nearby = np.flatnonzero(np.abs(spatial - spatial[z]).sum(axis=1) == 1)
            assert power == spin[i, nearby].sum() - sign * (6 - len(nearby))
            energy.append((i, j, iv.mpf(sign * w) / simplex, power))
        else:
            raise ValueError(f"unknown inequality {descr}")

    for descr, w in witness["eq"]:
        kind, sub, ref = descr
        assert kind == "ti" and type(w) is int
        assert len(sub) == len(ref) and len(sub) % 2 == 0
        for s in (sub, ref):
            assert s == sorted(set(s)) and all(0 <= i < 12 for i in s)
        reference = sorted(COORDS[j] for j in ref)
        congruent = False
        for perm, sg in OH_OPS:
            points = sorted(tuple(COORDS[j][perm[k]] * sg[k] for k in range(3)) for j in sub)
            shift = tuple(reference[0][k] - points[0][k] for k in range(3))
            if all(tuple(p[k] + shift[k] for k in range(3)) == r for p, r in zip(points, reference)):
                congruent = True
                break
        assert congruent
        linear -= w * (np.prod(spin[:, sub], axis=1) - np.prod(spin[:, ref], axis=1))

    # Write the Gibbs factors as powers of x=e^(2K), after removing their
    # common factor e^(-11K). The exterior reweighting also loses a common factor.
    powers = {p: x**p for p in range(-11, 12)}
    partitions = [sum(powers[int(e)] for e in exponent[4*m:4*m+4]) for m in range(1024)]
    conditional = [powers[int(e)] / (partitions[i//4] * int(count[o]))
                   for i, (e, o) in enumerate(zip(exponent, orb))]
    exterior = [powers[-int(c)] / (partitions[m] * int(count[orb[4*m]])) for m, c in enumerate(cross)]
    residual = {s: (powers[s] - 1) / (powers[s] + 1) for s in (-6, -4, -2, 0, 2, 4, 6)}

    const = [-lam0 for _ in range(n)]
    ci = [-(powers[2]+1)/(powers[2]-1) for _ in range(n)]
    c0 = [iv.mpf(0) for _ in range(n)]
    c1 = [iv.mpf(0) for _ in range(n)]
    for i in range(4096):
        o = orb[i]
        p = conditional[i]
        s = spin[i]
        rl, rr = int(s[0]) - residual[hs_l[i]], int(s[1]) - residual[hs_r[i]]
        a, b = abs(hs_l[i]) // 2, abs(hs_r[i]) // 2
        coeff = iv.mpf(int(linear[i])) / simplex
        for ell, (j, k) in zip(lamd, pair):
            coeff -= ell * int(s[j] * s[k])
        const[o] += p * coeff
        ci[o] += p * int(s[pair[0][0]] * s[pair[0][1]])
        for u, wt in us:
            ul, ur = u[a], u[b]
            gl, gr = ul * ul, ur * ur
            c0[o] += p * wt * ((2 * ul - gl)*rl**2 + (2 * ur - gr)*rr**2) / 2
            c1[o] += p * wt * (2 * rho * ((gl - ul)*rl**2 + (gr - ur)*rr**2) - 2 * ul*ur*rl*rr)

    for (which, flag), M in Q.items():
        dim, a, b, allowed = prs[which, flag]
        denominator = vector_scale**2 * simplex
        for i in np.flatnonzero(allowed):
            q = M[a[i], b[i]]
            if q:
                prob = exterior[i//4] if which == "c" else conditional[i]
                const[orb[i]] -= prob * (iv.mpf(int(q)) / denominator)
    for i, j, w, power in energy:
        const[orb[i]] += w * powers[power] * conditional[i]
        const[orb[j]] -= w * conditional[j]

    values = [a+b*Iminus+c*J0+d*J1 for a,b,c,d in zip(const,ci,c0,c1)]
    margin = min(v.a for v in values)
    print(f"K={K} lower bound on M^2 across all 68 orbits: {iv.nstr(margin, 10)}", file=sys.stderr)
    assert margin > 0
    return str(K)




def verify_upper():
    witness = {
        'K': '0.229122',
        'ub': [
            [['rp', 'y', 45, [-745006, 372547596, -928012695, -415410]], 320349464758035],
            [['rp', 'y', 64, [700, 707105540, -707108023, 318]], 698118624019172],
            [['rp', 'y', 74, [119, -707107497, 707106066, 835]], 230131248680794],
            [['rp', 'y', 77, [-927762824, 23061340, -20285453, 371904313]], 7863002991505],
            [['rp', 'y', 91, [0, 707106549, -707107013, 232]], 47726486198255],
            [['rp', 'y', 7, [228335452, 240097854, -915466473, 228335452]], 725197204514815],
            [['rp', 'y', 4, [-37689357, -308000778, 946069344, -93101179]], 844885373455399],
            [['rp', 'c', 0, [0, 0, 5874086, -25212038, -5874086, 25212038, 0, 0, 19186278, -82349007, 434605463, -434605463, 230864608, -230864608, 82349007, -19186278, -19186278, 82349007, -230864608, 230864608, -434605463, 434605463, -82349007, 19186278, 0, 0, 25212038, -5874086, -25212038, 5874086, 0, 0]], 4406827348645],
            [['rp', 'y', 56, [-149154958, 339751191, -916555904, -149154958]], 4162710847495],
            [['rp', 'y', 75, [322811552, -799823494, 501052545, -70862031]], 19666189083198],
            [['rp', 'y', 101, [-308929426, -821179722, 427058826, 218740106]], 8263430266268],
            [['rp', 'c', 0, [135556788, 250420023, -148018226, 19475900, -148018226, 19475900, -184064210, 184064210, -148018226, 19475900, -255929717, 255929717, -255929717, 255929717, -19475900, 148018226, -148018226, 19475900, -255929717, 255929717, -255929717, 255929717, -19475900, 148018226, -184064210, 184064210, -19475900, 148018226, -19475900, 148018226, -250420023, -135556788]], 2441770198269],
            [['rp', 'c', 0, [0, 0, -8903134, -755840, 8903134, 755840, 0, 0, 21638208, 1836997, -192217852, 192217852, -460978170, 460978170, -1836997, -21638208, -21638208, -1836997, 460978170, -460978170, 192217852, -192217852, 1836997, 21638208, 0, 0, 755840, 8903134, -755840, -8903134, 0, 0]], 7166598229867],
            [['rp', 'y', 40, [-4787296, -585912622, 385726167, 712670194]], 8702069296802],
            [['rp', 'y', 68, [261666655, -945691242, -76088345, 177226407]], 53481253919379],
            [['rp', 'c', 0, [-75378107, -48068278, 72521332, -116364170, 72521332, -116364170, 73207898, -73207898, 72521332, -116364170, 318625538, -318625538, 318625538, -318625538, 116364170, -72521332, 72521332, -116364170, 318625538, -318625538, 318625538, -318625538, 116364170, -72521332, 73207898, -73207898, 116364170, -72521332, 116364170, -72521332, 48068278, 75378107]], 6875196744859],
            [['rp', 'y', 3, [-80342908, 440155238, -868916977, 211640431]], 759525314412757],
            [['rp', 'y', 14, [-13315627, -457139490, 889195633, -13315627]], 241789028008446],
            [['rp', 'y', 33, [110625, -398304113, 914869508, 66087862]], 98288722970180],
            [['rp', 'y', 56, [-44555575, -141267199, 987964159, -44555575]], 10165937854646],
            [['rp', 'y', 65, [75196193, -734161846, 668003762, -95513827]], 474819000853413],
            [['rp', 'y', 67, [-128230585, 653590856, -698952585, 260463423]], 34180835115105],
            [['rp', 'y', 76, [4125985, -736031271, 676934021, 1129323]], 339343277799442],
            [['rp', 'y', 110, [892261142, -319223251, -319223251, 7942663]], 23015044893016],
            [['rp', 'y', 111, [-93262824, -802818328, 587495289, 40423558]], 48851699051861],
            [['rp', 'c', 0, [193316850, -38520072, -138831584, 36357312, -138831584, 36357312, -282606238, 282606238, -138831584, 36357312, -234002124, 234002124, -234002124, 234002124, -36357312, 138831584, -138831584, 36357312, -234002124, 234002124, -234002124, 234002124, -36357312, 138831584, -282606238, 282606238, -36357312, 138831584, -36357312, 138831584, 38520072, -193316850]], 253753622203765],
            [['rp', 'c', 0, [0, 0, -313261095, 90197962, -313261095, 90197962, -193555233, -193555233, 313261095, -90197962, 0, 0, 0, 0, 90197962, -313261095, 313261095, -90197962, 0, 0, 0, 0, 90197962, -313261095, 193555233, 193555233, -90197962, 313261095, -90197962, 313261095, 0, 0]], 68248622536015],
            [['rp', 'c', 0, [0, 0, -100914643, 63965999, -100914643, 63965999, -470583862, 470583862, 100914643, -63965999, 0, 0, 0, 0, -63965999, 100914643, 100914643, -63965999, 0, 0, 0, 0, -63965999, 100914643, 470583862, -470583862, 63965999, -100914643, 63965999, -100914643, 0, 0]], 25647992232605],
            [['rp', 'c', 0, [-216937248, 520964225, 119600650, -167786355, 119600650, -167786355, 50113082, 50113082, 119600650, -167786355, -40882636, -40882636, -40882636, -40882636, -167786355, 119600650, 119600650, -167786355, -40882636, -40882636, -40882636, -40882636, -167786355, 119600650, 50113082, 50113082, -167786355, 119600650, -167786355, 119600650, 520964225, -216937248]], 53946478977908],
            [['rp', 'y', 5, [-75615448, 669242842, -736464489, -63374900]], 121774378431163],
            [['rp', 'y', 7, [-108946358, -471658400, 868216411, -108946358]], 286794550839244],
            [['rp', 'y', 13, [-4694355, -447779058, 894119590, -4694355]], 325067835579622],
            [['rp', 'y', 14, [-7435646, -467131830, 884125147, -7435646]], 84771844260797],
            [['rp', 'y', 28, [59950141, 249885276, -964556535, 59950141]], 86894025327786],
            [['rp', 'y', 32, [-29569296, -220735387, 974179665, -37088098]], 34020939466280],
            [['rp', 'y', 33, [82891211, -687109597, -96506223, 715329293]], 22212918242419],
            [['rp', 'y', 79, [-158258251, -826999682, 538470707, 32789460]], 25251956796008],
            [['rp', 'y', 111, [591802616, 335743147, -732724399, 12694826]], 11187083310997],
            [['rp', 'c', 0, [-13230382, 376848280, -58415975, 63849105, -58415975, 63849105, -9203080, 9203080, -58415975, 63849105, -286218623, 286218623, -286218623, 286218623, -63849105, 58415975, -58415975, 63849105, -286218623, 286218623, -286218623, 286218623, -63849105, 58415975, -9203080, 9203080, -63849105, 58415975, -63849105, 58415975, -376848280, 13230382]], 17226712023527],
            [['rp', 'c', 0, [0, 0, -33155596, 61911463, 33155596, -61911463, 0, 0, 82268284, -153619611, 181418147, -181418147, 426366131, -426366131, 153619611, -82268284, -82268284, 153619611, -426366131, 426366131, -181418147, 181418147, -153619611, 82268284, 0, 0, -61911463, 33155596, 61911463, -33155596, 0, 0]], 64439977708037],
            [['rp', 'c', 0, [-220371167, 552336435, 109263341, -139644557, 109263341, -139644557, 54395068, 54395068, 109263341, -139644557, -60595058, -60595058, -60595058, -60595058, -139644557, 109263341, 109263341, -139644557, -60595058, -60595058, -60595058, -60595058, -139644557, 109263341, 54395068, 54395068, -139644557, 109263341, -139644557, 109263341, 552336435, -220371167]], 19242441093546],
            [['rp', 'c', 0, [0, 0, 302990585, -118170350, 302990585, -118170350, 196124825, 196124825, -302990585, 118170350, 0, 0, 0, 0, -118170350, 302990585, -302990585, 118170350, 0, 0, 0, 0, -118170350, 302990585, -196124825, -196124825, 118170350, -302990585, 118170350, -302990585, 0, 0]], 41830449844311],
            [['rp', 'c', 0, [0, 0, -132643483, 91773458, -132643483, 91773458, -444934464, 444934464, 132643483, -91773458, 0, 0, 0, 0, -91773458, 132643483, 132643483, -91773458, 0, 0, 0, 0, -91773458, 132643483, 444934464, -444934464, 91773458, -132643483, 91773458, -132643483, 0, 0]], 93830881444388],
            [['rp', 'y', 0, [256903483, -811261486, -324440452, 413030018]], 8658526882475],
            [['rp', 'y', 13, [-326459614, 848600901, 258311346, -326459614]], 575373327277],
            [['rp', 'y', 25, [115473311, 234369063, -964670813, -33871510]], 309545427411069],
            [['rp', 'y', 40, [-15472158, -493578129, 727578101, 476205156]], 27212138818385],
            [['rp', 'y', 65, [35047599, -646485493, 746887683, -151614519]], 382578804912056],
            [['rp', 'y', 69, [-77167622, 737054607, -652508867, 158201905]], 368276340027283],
            [['rp', 'y', 77, [-24311276, -678041446, 732015581, -61821909]], 6452277992059],
            [['rp', 'y', 100, [-858877200, -105326330, -105326330, 490043552]], 5890170931576],
            [['obj', [984509842, 991769117, 1015561262, 1055639592]], 1000000000000],
        ],
        'eq': [
            [['ti', [3, 9], [2, 8]], 3780031617263],
            [['ti', [0, 1, 3, 4], [0, 1, 2, 3]], -13402525715006],
            [['ti', [0, 3, 4, 5], [0, 1, 2, 3]], 1341199904590],
            [['ti', [0, 2, 3, 5], [0, 1, 3, 5]], -4835053186354],
            [['ti', [0, 2, 3, 8], [0, 1, 3, 9]], 3532435724900],
            [['ti', [0, 3, 8, 9], [0, 3, 7, 8]], 986707309016],
            [['ti', [2, 3, 4, 8], [0, 3, 7, 9]], -987242414879],
            [['ti', [3, 4, 5, 8], [0, 3, 7, 10]], 250753645969],
            [['ti', [2, 3, 5, 8], [0, 3, 9, 10]], -2434809207879],
            [['ti', [3, 4, 5, 6], [0, 7, 8, 9]], 130009839979],
            [['ti', [0, 8, 9, 10], [0, 7, 8, 10]], 5080946371818],
            [['ti', [3, 4, 5, 11], [2, 3, 4, 10]], -26456872323],
            [['ti', [0, 1, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5]], -4446538990021],
            [['ti', [0, 1, 3, 4, 5, 8], [0, 1, 2, 3, 5, 8]], -1915129744417],
            [['ti', [0, 2, 3, 4, 5, 10], [0, 1, 3, 4, 5, 11]], -396308709604],
            [['ti', [2, 3, 4, 5, 6, 8], [0, 3, 7, 9, 10, 11]], 686901869025],
        ],
    }
    return refined_main(witness)


if __name__ == "__main__":
    upper_endpoint = verify_upper()
    lower_endpoint = run_lower()
    print(json.dumps({"interval": [lower_endpoint, upper_endpoint]}))
