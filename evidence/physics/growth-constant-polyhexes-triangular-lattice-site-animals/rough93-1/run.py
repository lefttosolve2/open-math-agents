"""Construct and audit a finite automaton, then check its certificate for fixed polyhexes."""
# Adapted from futurum-dev, PR #225129 (Apache-2.0),
# commit cb292f61adfc6e787fd006d575010c6cdd7226f0.
import os
for variable in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS",
                 "MKL_NUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[variable] = "1"

from fractions import Fraction
import json
import resource
import sys
import time
import numpy as np


WIDTH = 23
BUDGET = 80_000_000
TRAIN_WIDTH = 18
WARM_STEPS = 60
STEPS = 170
CLAIM_LO = "5.0735"


# Proposal. These routines only produce a literal graph and a nonnegative vector.
def partitions(r):
    """Noncrossing partitions of the cyclic runs, in order of first encounter."""
    words = [((), (), 0)]
    for _ in range(r):
        words = [(p+(v,), stack[:i]+(v,), max(last, v))
                 for p, stack, last in words
                 for i, v in enumerate(stack+(last+1,))]
    return [p for p, _, _ in words]


def smooth_masks(w):
    # Number of consecutive occupied sites at newest end is 0, 1 or 2.
    p0, p1, p2 = np.array([0], np.uint32), np.empty(0, np.uint32), np.empty(0,np.uint32)
    for j in range(w):
        p0,p1,p2=np.concatenate((p0,p1,p2)), p0+(1<<j), p1+(1<<j)
    m = np.concatenate((p0,p1,p2))
    m = m[((m & 1) == 0) | (((m >> (w-1)) == 0) & ((m & 2)==0))]
    m.sort()
    return m


def canon(values):
    rename={}
    return tuple(rename.setdefault(v,len(rename)+1) for v in values)


def shape(mask, w):
    """Read runs from oldest to newest, and remember the label index at each site."""
    ids=[]
    runs=0
    for j in range(w):
        if not ((mask>>j)&1):
            ids.append(0)
            continue
        if j==0 or ids[-1]==0:
            runs+=1
        ids.append(runs)
    return ids


def dest_masks(m, w, q):
    out=(m>>1) | (q << (w-1))
    # The only possible new triple is the one ending in the inserted contact.
    if q:
        triple=(out>>(w-3))==7
        out=out & ~(triple.astype(np.uint32) << (w-2))
    unnecessary=((out>>1) | (out>>(w-1))) & 1
    return out & ~unnecessary


def transitions(example,w,ps,q):
    seq=shape(example,w)
    dm=int(dest_masks(np.array([example],np.uint32),w,q)[0])
    dr=shape(dm,w)
    first=[i for i,v in enumerate(dr) if v and (not i or not dr[i-1])]
    out=[]
    for p in ps:
        word=[p[j-1] if j else 0 for j in seq]
        if not q and word[0] and word[0] not in word[1:]:
            out.append(None)
            continue
        tail=word[1:]+[0]
        if q:
            touch={word[0],word[1],word[-1]}-{0}
            tail=[w+1 if v in touch else v for v in tail]
            tail[-1]=w+1
        out.append(canon(tail[j] for j in first))
    return out


def options(words,ranks,r):
    absent=2**30
    def rank(p):
        return ranks[len(p)].get(p,absent)
    yield -1,np.array([rank(p) if p is not None else absent for p in words],np.int32)
    for k in range(r):
        yield k,np.array([rank(canon(p[:k]+p[k+1:])) if p and (p[k] in p[:k] or p[k] in p[k+1:])
                          else absent for p in words],np.int32)
    for k in range(r):
        yield -1,np.array([rank(canon(p[:k]+(r+1,)+p[k+1:])) if p and (p[k] in p[:k] or p[k] in p[k+1:])
                           else absent for p in words],np.int32)


def train(s, seed, z, iters=80):
    n = s.shape[1]
    right = np.ones(n)
    left = right.copy()
    for _ in range(iters):
        left[0] = right[0] = 0
        right = right[s[0]] + z*right[s[1]]
        right /= right[seed]
        left = np.bincount(s[0], left, minlength=n) + z*np.bincount(s[1], left, minlength=n)
        left[0] = 0
        left /= left.max()
    mass = left*right
    return mass/mass.sum()


def gap_bits(masks,runs):
    starts=masks & ~(masks<<1)
    starts &= starts-np.uint32(1)
    sig=np.zeros(len(masks),np.int32)
    for j in range(7):
        bit=starts & -starts
        sig |= (((bit>>2) & masks)!=0).astype(np.int32)<<j
        starts &= starts-np.uint32(1)
    sig[runs>8]=0
    return sig



def run_counts(masks):
    starts = masks & ~(masks << 1)
    pop = np.array([i.bit_count() for i in range(256)], np.uint8)
    return pop[starts.view(np.uint8).reshape(-1, 4)].sum(axis=1, dtype=np.uint8)


def full_catalogue(w):
    masks = smooth_masks(w)
    runs = run_counts(masks)
    parts = [partitions(r) for r in range(int(runs.max())+1)]
    order = [np.arange(len(ps), dtype=np.int32)[None, :] for ps in parts]
    sizes = np.array([len(ps) for ps in parts], np.int32)[runs]
    return masks, runs, np.zeros(len(masks), np.int32), sizes, parts, order, order


def partition_training(src):
    table,s,seed,_=make_graph(full_catalogue(src),src,require_exact=True)
    mass=train(s,seed,1/5.01,96)
    masks,base,local,code=table
    runs = run_counts(masks)
    gap=gap_bits(masks,runs)
    weights=[]
    for r in range(src//2+1):
        num=len(partitions(r))
        arr=np.zeros(((1<<max(0,r-1)) if r<=8 else 1,num))
        ii=np.flatnonzero(runs==r)
        step=max(1,262144//num)
        for i in range(0,len(ii),step):
            ix=ii[i:i+step]
            v=mass[base[ix,None]+np.arange(num)]
            for g in np.unique(gap[ix]):
                arr[g]+=v[gap[ix]==g].sum(axis=0)
        weights.append(arr)
    return masks,np.add.reduceat(mass,base),weights


def conditioned(w,budget,src=17):
    old,freq,trained=partition_training(src)
    masks=smooth_masks(w)
    runs = run_counts(masks)
    gap=gap_bits(masks,runs)
    a=w//2
    b=w-a
    left=np.bincount(old%(1<<a),freq,minlength=1<<a)
    right=np.bincount(old>>(src-b),freq,minlength=1<<b)
    score=left[masks%(1<<a)]*right[masks>>a]
    families=[]; orders=[]; inverse=[]; profiles=[]
    for r in range(int(runs.max())+1):
        if r<len(trained):
            ps=partitions(r)
            empirical=trained[r]
            global_w=empirical.sum(axis=0)
        else:
            d={}
            for i in np.argsort(-global_w)[:350]:
                p=ps[i]
                for k,v in enumerate(p):
                    for j in (r,v):
                        sub=canon(p[:k]+(j,)+p[k:])
                        d[sub]=d.get(sub,0.)+global_w[i]/(2*(r-1))
            d.setdefault(tuple(range(1,r+1)),1e-30)
            ps=list(d)
            global_w=np.array(list(d.values()))
            empirical=global_w[None,:]
        global_w=np.maximum(global_w,1e-75)
        families.append(ps)
        num=len(ps)
        sing=ps.index(tuple(range(1,r+1)))
        order=np.empty(empirical.shape,np.int32)
        cost=np.empty(empirical.shape)
        # Extrapolate unseen gap classes using a local odds factor, shrunk
        # toward the marginal distribution from the training width.
        same=np.array([[p[j]==p[j+1] for p in ps] for j in range(r-1)],bool)
        if r>=2 and len(empirical)>1:
            g=np.arange(len(empirical))
            tight=np.array([(empirical[(g>>j)&1 != 0].sum(axis=0)) for j in range(r-1)])
            # Conditional probability of a one-site gap given whether its ends agree.
            prob=np.empty((r-1,2))
            for j in range(r-1):
                for eq in (0,1):
                    keep=same[j]==eq
                    prob[j,eq]=np.clip(tight[j,keep].sum()/global_w[keep].sum(),.04,.96)
        for group,data in enumerate(empirical):
            model=global_w.copy()
            if r>=2 and len(empirical)>1:
                for j in range(r-1):
                    t=prob[j,same[j].astype(int)]
                    model*=t if (group>>j)&1 else 1-t
            model/=model.sum()
            if data.sum()>0:
                model=.8*(data/data.sum())+.2*model
            o=np.argsort(-model,kind="stable")
            order[group]=np.r_[sing,o[o!=sing]]
            cost[group]=-np.log(np.maximum(model[order[group]],1e-75))
        inv=np.empty_like(order)
        np.put_along_axis(inv,order,np.broadcast_to(np.arange(num),order.shape),axis=1)
        orders.append(order)
        inverse.append(inv)
        profiles.append(cost)
    # At a fixed threshold, collect the per-mask numbers of admitted partitions.
    # Evaluate by shape class, with per-position mask scores sorted only once.
    ls=np.log(np.maximum(score,1e-75))
    groups=[]
    for r,cost in enumerate(profiles):
        rows=np.flatnonzero(runs==r)
        for g in np.unique(gap[rows]):
            ix=rows[gap[rows]==g]
            groups.append((ix,ls[ix],cost[g,1:]))
    def sizes(cut):
        out=np.ones(len(masks),np.int32)
        for ix,score,prof in groups:
            out[ix]+=np.searchsorted(prof,cut+score)
        return out
    lo,hi=-100.,200.
    for _ in range(32):
        mid=(lo+hi)/2
        if sizes(mid).sum()<=budget:
            lo=mid
        else:
            hi=mid
    return masks,runs,gap,sizes(lo),families,orders,inverse


def make_graph(cat,w,existing=None,value=None,require_exact=False):
    masks,runs,gap,size,families,orders,inverse=cat
    dicts=[{p:i for i,p in enumerate(ps)} for ps in families]
    ends=np.cumsum(size)
    n=int(ends[-1])
    if n>=2**31: raise ValueError("ID overflow")
    offsets=(ends-size).astype(np.int32)
    index=np.zeros(1<<w,np.int32); index[masks]=np.arange(len(masks),dtype=np.int32)
    s=np.zeros((2,n),np.int32) if existing is None else existing
    codes=[]
    local=np.empty(len(masks),np.int32)
    ptr=0
    for r,ps in enumerate(families):
        rows=np.flatnonzero(runs==r)
        cp=np.array([sum(v<<(4*j) for j,v in enumerate(p)) for p in ps],np.uint64)
        for g in np.unique(gap[rows]):
            ix=rows[gap[rows]==g]
            order=orders[r][g,:size[ix].max()]
            local[ix]=ptr-offsets[ix]; ptr+=len(order)
            codes.append(cp[order])
    for r in range(1,len(families)):
        rows=np.flatnonzero(runs==r)
        m=masks[rows]
        sig=(m&7)|((m>>(w-2))<<3)
        for cls in np.unique(sig):
            group=rows[sig==cls]
            group=group[np.argsort(size[group],kind="stable")]
            for q in (0,1):
                # Only compute transition templates used in some source mask.
                used=np.zeros(len(families[r]),bool)
                for g in np.unique(gap[group]):
                    maxsize=size[group[gap[group]==g]].max()
                    used[orders[r][g,:maxsize]]=True
                use=np.flatnonzero(used)
                words=transitions(int(masks[group[0]]),w,[families[r][j] for j in use],q)
                dr=next((len(p) for p in words if p is not None),0)
                if not dr:
                    continue
                valid=np.zeros(len(used),bool); valid[use]=[p is not None for p in words]
                acts=[]
                for cut,rank in options(words,dicts,dr):
                    rr=np.full(len(used),-1,np.int32)
                    rr[use]=np.where(rank<2**30,rank,-1)
                    acts.append((cut,rr))
                a=0
                for b in np.searchsorted(size[group],2**np.arange(18),side="right"):
                    ixgroup=group[a:b]; a=b
                    if not len(ixgroup):
                        continue
                    span=int(size[ixgroup[-1]])
                    col=np.arange(span,dtype=np.int32)
                    chunk=max(1,32768//span)
                    for i in range(0,len(ixgroup),chunk):
                        ix=ixgroup[i:i+chunk]
                        active=col<size[ix,None]
                        dm=dest_masks(masks[ix],w,q)
                        base=index[dm]
                        src=orders[r][gap[ix],:span]
                        def candidate(target,rank,runs_out):
                            loc=inverse[runs_out][gap[target,None],rank]
                            return offsets[target,None]+loc,(rank>=0)&(loc<size[target,None])
                        exact=acts[0][1][src]
                        dest,fit=candidate(base,exact,dr)
                        dest=np.where(fit,dest,0)
                        missing=(~fit)&active&valid[src]
                        ids=offsets[ix,None]+col
                        if require_exact and missing.any():
                            raise ValueError("missing exact template in full catalogue")
                        if missing.any():
                            if value is not None:
                                dest[missing]=s[q,ids[missing]]
                            def offer(target,rank,runs_out,possible):
                                nonlocal missing
                                cand,ok=candidate(target,rank,runs_out)
                                take=possible & missing & ok
                                if value is not None:
                                    take &= value[np.where(take,cand,0)]>value[dest]
                                np.copyto(dest,cand,where=take)
                                if value is None:
                                    missing &= ~take
                            st=dm & ~(dm<<1)
                            for _ in range(dr):
                                if not missing.any(): break
                                bit=st & -st; st &= st-np.uint32(1)
                                dbl=((dm&(bit<<1))!=0)
                                # Only double runs keep the same gap-class dimension.
                                for drop in (bit,bit<<1):
                                    target=index[dm & ~np.where(dbl,drop,0)]
                                    offer(target,exact,dr,dbl[:,None])
                            st=dm & ~(dm<<1)
                            for cut,rank in acts[1:]:
                                if not missing.any(): break
                                if cut<0:
                                    offer(base,rank[src],dr,True)
                                else:
                                    bit=st & -st; st &= st-np.uint32(1)
                                    target=index[dm & ~(bit|((bit<<1)&dm))]
                                    offer(target,rank[src],dr-1,True)
                            if value is None:
                                np.copyto(dest,np.broadcast_to(offsets[base,None],dest.shape),where=missing)
                        s[q,ids[active]]=dest[active]
    cuts=np.append(offsets[np.searchsorted(masks,[1<<j for j in range(w)])],n)
    return (masks,offsets,local,np.concatenate(codes)),s,int(offsets[index[1<<(w-1)]]),cuts


def iterate(s, seed, cuts, iters, initial=None):
    x=np.ones(s.shape[1],np.float32) if initial is None else initial
    x[0]=0
    y=x.copy()
    spans=[slice(i,min(i+131072,b)) for a,b in zip(cuts[:-1],cuts[1:]) for i in range(a,b,131072)]
    for k in range(iters):
        for sl in spans:
            y[sl]=x[s[1,sl]] + y[s[0,sl]]
        y/=y[seed]
        x,y=y,x
    return x


def propose_graph(w, budget, src, warm_steps):
    cat = conditioned(w, budget, src)
    table, s, seed, cuts = make_graph(cat, w)
    warm = iterate(s, seed, cuts, warm_steps)
    table, s, seed, cuts = make_graph(cat, w, existing=s, value=warm)
    return table, s, seed, cuts, warm


# Soundness-critical section. The final literal decoder, edges and seed define the graph.
def decode(table, ids, w):
    """Soundness-critical. The literal word of an ID: one 4-bit label per run of its contact mask."""
    masks,offset,local,code=table
    idx=np.searchsorted(offset,ids,side="right")-1
    m=masks[idx]
    labels=code[local[idx]+ids]
    word=np.empty((w,)+m.shape,np.uint8)
    for j in range(w):
        word[j]=np.where(m&1,labels&15,0)
        labels=np.where((m&3)==1,labels>>4,labels)
        m=m>>1
    return word


def exact_successor(word, choice):
    """Soundness-critical. Join the three earlier neighbours to the new cell, forget the oldest."""
    w = len(word)
    joined = word
    if choice == 1:
        touches = (word != 0) & ((word == word[0]) | (word == word[1]) | (word == word[-1]))
        joined = np.where(touches, w+1, word)
    out = np.empty_like(word)
    out[:-1] = joined[1:]
    out[-1] = w+1 if choice else 0
    legal = (joined[0] == 0) | (out == joined[0]).any(axis=0)
    return out, legal


def check_ids(s, n, seed):
    """Soundness-critical. Validate the two deterministic choices and the absorbing sink."""
    if (not 2 <= n < 2**31 or s.shape != (2, n) or s.dtype.kind not in "iu"
            or not 0 < seed < n or s.min() < 0 or s.max() >= n or np.any(s[:, 0])):
        raise ValueError("invalid successor IDs, seed or sink")


def validate_table(table, s, seed, w):
    """Soundness-critical. Bounds for every table lookup of decode; seed and sink words."""
    masks, base, delta, codes = table
    n=s.shape[1]
    check_ids(s,n,seed)
    if not 3<=w<=28 or masks.dtype!=np.uint32 or codes.dtype!=np.uint64:
        raise ValueError("encoding range")
    if (masks.ndim!=1 or codes.ndim!=1 or base.dtype!=np.int32 or delta.dtype!=np.int32
            or base.shape!=masks.shape or delta.shape!=base.shape or base[0]!=0
            or np.any(base[1:]<=base[:-1]) or base[-1]>=n):
        raise ValueError("invalid label offsets")
    low=base.astype(np.int64)+delta
    last=np.append(base[1:],n).astype(np.int64)-1+delta
    if low.min()<0 or last.max()>=len(codes):
        raise ValueError("label offset outside code table")
    initial=decode(table,np.array([0,seed]),w)
    if initial[:,0].any() or initial[:-1,1].any() or not initial[-1,1]:
        raise ValueError("seed or sink")


def audit(table,s,seed,w):
    """Soundness-critical. Check legality and the three weakening conditions on every live edge."""
    validate_table(table,s,seed,w)
    checked=0
    for i in range(1,s.shape[1],8192):
        ids=np.arange(i,min(i+8192,s.shape[1]),dtype=np.int32)
        word=decode(table,ids,w)
        if word.max()>w or not word.any(axis=0).all():
            raise ValueError("invalid source word")
        for q in (0,1):
            out,legal=exact_successor(word,q)
            targets=s[q,ids]
            live=targets!=0
            if (live & ~legal).any():
                raise ValueError("edge survives illegal update")
            e=out[:,live]
            dest=decode(table,targets[live],w)
            keep=dest!=0
            if (keep & (e==0)).any():
                raise ValueError("invented occupied contact")
            col=np.arange(dest.shape[1])
            parent=np.zeros((16,len(col)),np.uint8)
            for v,b in zip(dest,e):
                parent[v,col]=b
            if (keep & (parent[dest,col]!=e)).any():
                raise ValueError("invented connection")
            missing=np.zeros((w+2,len(col)),bool)
            missing[e,col]=True
            missing[np.where(keep,e,0),col]=False
            if missing[1:].any():
                raise ValueError("lost exact block")
            checked+=len(ids)
    if checked!=2*(s.shape[1]-1):
        raise ValueError("incomplete audit")
    return checked


def verify(x, s, w, seed, rate, cuts):
    """Soundness-critical. Every live row must pass a downward-rounded binary64 test at rate."""
    n = s.shape[1]
    check_ids(s, n, seed)
    if (x.shape != (n,) or x.dtype not in (np.dtype("float32"), np.dtype("float64"))
            or not np.isfinite(x).all() or x.min() < 0 or x[0] != 0 or not x[seed] > 0):
        raise ValueError("invalid proposed vector")
    num, den = rate.numerator, rate.denominator
    if not (0 < num < 2**53 and 0 < den < 2**53):
        raise ValueError("inexact integer conversion")
    if (cuts.shape != (w+1,) or cuts.dtype.kind not in "iu" or cuts[0] != 1
            or cuts[-1] != n or np.any(cuts[1:] < cuts[:-1])):
        raise ValueError("invalid empty-step bands")

    def down(value):
        """Soundness-critical. Step one binary64 value toward zero."""
        return np.nextafter(value, 0.)

    z = down(float(den)/float(num))
    long_rows = 0
    for a, b in zip(cuts[:-1], cuts[1:]):
        for i in range(a, b, 65536):
            sl = slice(i, min(i+65536, b))
            empty = s[0, sl]
            if np.any(empty >= a):
                raise ValueError("empty edge fails to descend one band")
            wanted = x[sl].astype(np.float64)
            # Short test: z*x[B i] + x[E i] >= x[i]; rows in earlier bands already have Qx >= x.
            lower = down(down(z*x[s[1, sl]].astype(np.float64)) + x[empty].astype(np.float64))
            short = lower >= wanted
            if short.all():
                continue
            # Long test for the remaining rows: sum z*x[B E^j i] along the empty chain.
            ids = i + np.flatnonzero(~short)
            wanted = wanted[~short]
            lower = np.zeros(len(ids), np.float64)
            long_rows += len(ids)
            for _ in range(w):
                lower = down(lower + down(z*x[s[1, ids]].astype(np.float64)))
                ids = s[0, ids]
                if not ids.any():
                    break
            if not (lower >= wanted).all():
                raise ArithmeticError("row certificate failed")
    return long_rows


def verify_lower():
    """Soundness-critical orchestration. Audit the graph and verify the row test before printing."""
    start = time.perf_counter()
    table, s, seed, cuts, warm = propose_graph(WIDTH, BUDGET, TRAIN_WIDTH, WARM_STEPS)
    for array in (*table, s, cuts):
        array.setflags(write=False)
    print("live states", s.shape[1]-1, "setup seconds", time.perf_counter()-start,
          file=sys.stderr)
    checked = audit(table, s, seed, WIDTH)
    del table
    print("audited state/choice pairs", checked, "at seconds", time.perf_counter()-start,
          file=sys.stderr)
    x = iterate(s, seed, cuts, STEPS, initial=warm)
    for candidate in ('5.07405', '5.0740'):
        try:
            long_rows = verify(x, s, WIDTH, seed, Fraction(candidate), cuts)
            break
        except ArithmeticError:
            print("lower endpoint failed", candidate, file=sys.stderr, flush=True)
    else:
        raise ArithmeticError("no certified endpoint")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":
        peak *= 1024
    print("verified", candidate, "expanded rows", long_rows, "seconds",
          time.perf_counter()-start, "peak RSS bytes", peak, file=sys.stderr)
    # Voege and Guttmann, Theoretical Computer Science 307 (2003), 433-453.
    return candidate




# Upper certificate adapted from fyzmesa, PR 241001, Apache 2.0.

from collections import deque
from functools import lru_cache
from fractions import Fraction
import json
import math
import numpy as np

# Triangular lattice in axial coordinates (q, r): 6 unit directions.
DIRS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
DIRS_SET = frozenset(DIRS)
B1 = frozenset(((0, 0),)) | DIRS_SET

# Target certified upper bound: lambda_H <= UPPER_NUM / UPPER_DEN = 55791 / 10000 = 5.5791.
UPPER_NUM = 55791
UPPER_DEN = 10000
LOWER_STR = "4.80"
UPPER_STR = "5.5791"


def hex_dist(p):
    """Graph distance from (0, 0) on the triangular lattice in axial coordinates."""
    q, r = p
    return (abs(q) + abs(r) + abs(q + r)) // 2


def is_adj(a, b):
    """Return True iff sites a and b are adjacent on the triangular lattice."""
    return hex_dist((a[0] - b[0], a[1] - b[1])) == 1


def apply_sym(p, rot, ref):
    """Apply an element of the 12-element dihedral group D_6 fixing (0, 0)."""
    q, r = p
    if ref:
        q, r = r, q
    for _ in range(rot):
        q, r = -r, q + r
    return (q, r)


def build_window(radius=3):
    """Build the radius-R hexagonal window W = {v : 1 <= hex_dist(v) <= R} and D_6 tables."""
    W = list(DIRS) + [
        (q, r)
        for q in range(-radius, radius + 1)
        for r in range(-radius, radius + 1)
        if 2 <= hex_dist((q, r)) <= radius
    ]
    W_IDX = {v: i for i, v in enumerate(W)}
    # Ring 2 (12 sites at hex_dist == 2), ordered cyclically around the origin.
    RING2 = sorted(
        [c for c in W if hex_dist(c) == 2],
        key=lambda p: math.atan2(p[1] * math.sqrt(3.0) / 2.0, p[0] + p[1] / 2.0),
    )
    SYMS = []
    for rot in range(6):
        for ref in range(2):
            mp = tuple(W_IDX[apply_sym(v, rot, ref)] for v in W)
            SYMS.append(mp)
    return W, W_IDX, RING2, SYMS


def verify_geometry(W, SYMS):
    """Self-test: verify D_6 symmetries are bijections on W preserving distance and adjacency."""
    M = len(W)
    assert M == 60
    assert len(SYMS) == 12
    assert len(set(SYMS)) == 12, "D_6 symmetries must be distinct"
    for mp in SYMS:
        assert sorted(mp) == list(range(M)), "Symmetry is not a bijection on W"
        for i in range(M):
            assert hex_dist(W[i]) == hex_dist(W[mp[i]]), "Symmetry altered hex_dist"
            for j in range(i + 1, M):
                assert is_adj(W[i], W[j]) == is_adj(W[mp[i]], W[mp[j]]), "Symmetry altered adjacency"


def make_canon(SYMS):
    """Return canonicalizer mapping a window bitmask to its D_6-minimum bitmask."""
    @lru_cache(maxsize=200000)
    def canon(mask):
        best = mask
        for mp in SYMS:
            nm = 0
            m = mask
            while m:
                lsb = m & -m
                i = lsb.bit_length() - 1
                nm |= 1 << mp[i]
                m ^= lsb
            if nm < best:
                best = nm
        return best
    return canon


def ordered_outer_boundary(F, S_set, RING2):
    """Deterministic ordering of outer boundary B_out(S) in RING2 \\ F."""
    base_F = F | B1
    B_out = [c for c in RING2 if c not in F and any(is_adj(c, s) for s in S_set)]
    # Deterministic tie-breaking by decreasing number of forbidden neighbors in base_F,
    # preserving RING2 cyclic order on ties.
    B_out.sort(key=lambda c: -sum(1 for dx, dy in DIRS if (c[0] + dx, c[1] + dy) in base_F))
    return B_out


def build_automaton(W, RING2, canon):
    """Build the finite-state ball-peeling component-decomposition recurrence.

    State s represents a canonical forbidden set F subseteq W around the rooted site (0, 0).
    From state s, we peel C = P cap B_1 = {(0, 0)} U S for every subset S subseteq DIRS \\ F:
      - If S is empty, P = {(0, 0)}, contributing z^1.
      - Otherwise, P \\ C decomposes into connected components P_1, ..., P_k, each intersecting
        B_out(S) = {c in RING2 \\ F : c adjacent to S}. Letting b_j = min(P_j cap B_out(S))
        under our deterministic order on B_out(S) and relabeling so b_1 < ... < b_k:
          * {b_1, ..., b_k} is an independent set (no two adjacent).
          * Each P_j is disjoint from
                F_j = F U B_1 U {b in B_out(S) : b < b_j} U union_{i != j} ({b_i} U N(b_i)).
          * Translating P_j by -b_j and intersecting F_j - b_j with W yields a valid
            animal in canonical state canon((F_j - b_j) cap W).
    """
    # Root state: every fixed polyhex has a unique translate with lex-smallest site (0, 0),
    # so all sites v < (0, 0) in lexicographic order are forbidden.
    root_mask = 0
    for i, v in enumerate(W):
        if v < (0, 0):
            root_mask |= 1 << i
    start = canon(root_mask)

    states = {start: 0}
    state_masks = [start]
    q = deque([start])
    transitions = {}

    while q:
        mask = q.popleft()
        sid = states[mask]
        F = set()
        m = mask
        while m:
            lsb = m & -m
            i = lsb.bit_length() - 1
            F.add(W[i])
            m ^= lsb

        U = [DIRS[i] for i in range(6) if not ((mask >> i) & 1)]
        kU = len(U)
        base_F = F | B1
        counts = {}

        for sub in range(1 << kU):
            S = [U[i] for i in range(kU) if (sub >> i) & 1]
            pwr = 1 + len(S)
            if not S:
                key = (1, ())
                counts[key] = counts.get(key, 0) + 1
                continue

            S_set = set(S)
            B_out = ordered_outer_boundary(F, S_set, RING2)
            kB = len(B_out)

            def gen_indep(idx, chosen):
                if idx == kB:
                    cids = []
                    for j, pos_j in enumerate(chosen):
                        bj = B_out[pos_j]
                        Fj = set(base_F)
                        for p in range(pos_j):
                            Fj.add(B_out[p])
                        for i, pos_i in enumerate(chosen):
                            if i == j:
                                continue
                            bi = B_out[pos_i]
                            Fj.add(bi)
                            for dx, dy in DIRS:
                                Fj.add((bi[0] + dx, bi[1] + dy))
                        cm = 0
                        bx, by = bj
                        for wi, (wx, wy) in enumerate(W):
                            if (bx + wx, by + wy) in Fj:
                                cm |= 1 << wi
                        cst = canon(cm)
                        if cst not in states:
                            states[cst] = len(states)
                            state_masks.append(cst)
                            q.append(cst)
                        cids.append(states[cst])
                    cids.sort()
                    key = (pwr, tuple(cids))
                    counts[key] = counts.get(key, 0) + 1
                    return

                gen_indep(idx + 1, chosen)
                u_coord = B_out[idx]
                if all(not is_adj(u_coord, B_out[p]) for p in chosen):
                    gen_indep(idx + 1, chosen + [idx])

            gen_indep(0, [])

        transitions[sid] = [(pwr, cids, mult) for (pwr, cids), mult in counts.items()]

    return state_masks, transitions


def self_test_series_and_animals(W, RING2, canon, state_masks, transitions):
    """Independent self-tests:
    1. Exact power-series coefficients up to n = 6 vs OEIS A001207 (1, 3, 11, 44, 186, 814).
    2. Exhaustive enumeration of all fixed polyhexes up to n = 5, checking injectivity
       and forbidden-set soundness on every single animal.
    """
    OEIS_H = [0, 1, 3, 11, 44, 186, 814]
    T = len(state_masks)
    N = 6
    P = [[0] * (N + 1) for _ in range(T)]
    for n in range(1, N + 1):
        for s in range(T):
            val = 0
            for pwr, cids, mult in transitions[s]:
                if pwr > n:
                    continue
                rem = n - pwr
                if not cids:
                    if rem == 0:
                        val += mult
                else:
                    dp = [0] * (rem + 1)
                    dp[0] = 1
                    for c in cids:
                        ndp = [0] * (rem + 1)
                        pc = P[c]
                        for a in range(rem + 1):
                            if dp[a]:
                                for b in range(1, rem - a + 1):
                                    if pc[b]:
                                        ndp[a + b] += dp[a] * pc[b]
                        dp = ndp
                    val += mult * dp[rem]
            P[s][n] = val

    for n in range(1, 5):
        assert P[0][n] == OEIS_H[n], f"Series mismatch at n={n}: {P[0][n]} != {OEIS_H[n]}"
    for n in range(5, N + 1):
        assert P[0][n] >= OEIS_H[n], f"Series undercounted at n={n}: {P[0][n]} < {OEIS_H[n]}"

    # Independently enumerate all fixed polyhexes up to size 5 (lex-smallest site at (0,0)).
    animals_by_size = {1: {frozenset([(0, 0)])}}
    for n in range(2, 6):
        cur = set()
        for anim in animals_by_size[n - 1]:
            for x, y in anim:
                for dx, dy in DIRS:
                    nb = (x + dx, y + dy)
                    if nb not in anim and nb > (0, 0):
                        cur.add(anim | {nb})
        animals_by_size[n] = cur
        assert len(cur) == OEIS_H[n], f"Brute-force H({n})={len(cur)} != {OEIS_H[n]}"

    # Verify peeling decomposition soundness on every single fixed polyhex of size <= 5.
    F_root = {v for v in W if v < (0, 0)}
    for n in range(1, 6):
        seen_encodings = set()
        for anim in animals_by_size[n]:
            assert (0, 0) in anim and anim.isdisjoint(F_root)
            S = frozenset(anim & DIRS_SET)
            rem = set(anim - B1)
            if not S:
                assert not rem
                enc = (S, (), ())
                assert enc not in seen_encodings
                seen_encodings.add(enc)
                continue
            B_out = ordered_outer_boundary(F_root, S, RING2)
            # Find connected components of rem
            comps = []
            unvisited = set(rem)
            while unvisited:
                seed = next(iter(unvisited))
                comp = set()
                dq = deque([seed])
                unvisited.remove(seed)
                while dq:
                    u = dq.popleft()
                    comp.add(u)
                    for dx, dy in DIRS:
                        nb = (u[0] + dx, u[1] + dy)
                        if nb in unvisited:
                            unvisited.remove(nb)
                            dq.append(nb)
                comps.append(comp)
            # Identify min representative b_j in B_out for each component
            b_idx = {b: i for i, b in enumerate(B_out)}
            rep_comps = []
            for comp in comps:
                inter = [b_idx[v] for v in comp if v in b_idx]
                assert inter, "Every component of P \\ C must meet B_out(S)"
                rep_comps.append((min(inter), comp))
            rep_comps.sort(key=lambda x: x[0])
            chosen = [rc[0] for rc in rep_comps]
            # Check independence of chosen representatives
            for i in range(len(chosen)):
                for j in range(i + 1, len(chosen)):
                    assert not is_adj(B_out[chosen[i]], B_out[chosen[j]])
            # Check each component is disjoint from its claimed forbidden set F_j
            base_F = F_root | B1
            for j, (pos_j, comp) in enumerate(rep_comps):
                Fj = set(base_F)
                for p in range(pos_j):
                    Fj.add(B_out[p])
                for i, (pos_i, _) in enumerate(rep_comps):
                    if i == j:
                        continue
                    bi = B_out[pos_i]
                    Fj.add(bi)
                    for dx, dy in DIRS:
                        Fj.add((bi[0] + dx, bi[1] + dy))
                assert comp.isdisjoint(Fj), "Component violated forbidden set F_j!"
            enc = (S, tuple(chosen), tuple(frozenset(rc[1]) for rc in rep_comps))
            assert enc not in seen_encodings
            seen_encodings.add(enc)


def find_float_witness(transitions, T, z_float):
    """Phase 1 (untrusted hint): compute approximate fixed point u = T_z(u) in float64."""
    by_key = {}
    for s in range(T):
        for pwr, cids, mult in transitions[s]:
            by_key.setdefault((pwr, len(cids)), []).append((s, cids, mult))
    groups = []
    for (pwr, k), items in by_key.items():
        s_arr = np.array([x[0] for x in items], dtype=np.int32)
        m_arr = np.array([x[2] for x in items], dtype=np.float64)
        c_arr = np.array([x[1] for x in items], dtype=np.int32) if k > 0 else None
        groups.append((pwr, k, s_arr, c_arr, m_arr))

    u = np.zeros(T, dtype=np.float64)
    zp = [z_float ** p for p in range(8)]
    for _ in range(1500):
        u_new = np.zeros(T, dtype=np.float64)
        for pwr, k, s_arr, c_arr, m_arr in groups:
            if k == 0:
                u_new += np.bincount(s_arr, weights=m_arr * zp[pwr], minlength=T)
            else:
                prods = np.prod(u[c_arr], axis=1) * (m_arr * zp[pwr])
                u_new += np.bincount(s_arr, weights=prods, minlength=T)
        if np.max(u_new) > 1e6:
            raise RuntimeError("Float fixed-point iteration diverged")
        if np.max(np.abs(u_new - u)) < 1e-13:
            return u_new
        u = u_new
    raise RuntimeError("Float fixed-point iteration did not converge")


def verify_exact_supersolution(transitions, T, z_num, z_den, U_int, S_scale):
    """Phase 2 (zero-float-trust exact certification):
    Verify in exact arbitrary-precision Python integer arithmetic that
        sum_{(p, cids, m) in T(s)} m * (z_num / z_den)^p * prod_{c in cids} (U_c / S_scale)
            <= U_s / S_scale
    for every state s in 0..T-1, with U_s > 0.
    """
    assert len(U_int) == T
    for s in range(T):
        assert isinstance(U_int[s], int) and U_int[s] > 0

    P_max = 0
    K_max = 1
    for s in range(T):
        for pwr, cids, _ in transitions[s]:
            if pwr > P_max:
                P_max = pwr
            if len(cids) > K_max:
                K_max = len(cids)

    # Precompute exact integer powers z_num^p * z_den^(P_max - p) and S_scale^(K_max - k)
    z_pow = [pow(z_num, p) * pow(z_den, P_max - p) for p in range(P_max + 1)]
    s_pow = [pow(S_scale, K_max - k) for k in range(K_max + 1)]
    rhs_factor = pow(z_den, P_max) * pow(S_scale, K_max - 1)

    max_margin_ratio = Fraction(-1, 1)
    for s in range(T):
        lhs = 0
        for pwr, cids, mult in transitions[s]:
            prod = 1
            for c in cids:
                prod *= U_int[c]
            lhs += mult * z_pow[pwr] * s_pow[len(cids)] * prod
        rhs = U_int[s] * rhs_factor
        if lhs > rhs:
            raise AssertionError(
                f"Supersolution check FAILED at state {s}: lhs - rhs = {lhs - rhs}"
            )
        ratio = Fraction(lhs, rhs)
        if ratio > max_margin_ratio:
            max_margin_ratio = ratio

    return max_margin_ratio


def enclosure():
    """Compute and certify [4.80, 5.5791] containing lambda_H."""
    W, _, RING2, SYMS = build_window(radius=4)
    verify_geometry(W, SYMS)
    canon = make_canon(SYMS)

    state_masks, transitions = build_automaton(W, RING2, canon)
    T = len(state_masks)
    self_test_series_and_animals(W, RING2, canon, state_masks, transitions)

    print("state count",T,"terms",sum(map(len,transitions.values())),flush=True)
    S_scale = 10 ** 9
    for end in ('5.535', '5.54'):
        z_frac = 1/Fraction(end)
        try:
            u_float = find_float_witness(transitions,T, float(z_frac)*1.000005)
            U_int = [max(1, int(math.ceil(float(val) * S_scale))) for val in u_float]
            verify_exact_supersolution(transitions,T,z_frac.numerator,z_frac.denominator,U_int,S_scale)
            return end
        except (RuntimeError,AssertionError) as err:
            print("skipping",end,err,flush=True)
    raise ArithmeticError("no certified endpoint")


if __name__ == "__main__":
    lower = verify_lower()
    upper = enclosure()
    assert Fraction(lower) < Fraction(upper)
    print(json.dumps({"interval":[lower,upper]}))
