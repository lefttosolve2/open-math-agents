"""Finite-memory upper bound on the taxi-walk connective constant."""
from fractions import Fraction
import json
import os
from time import monotonic
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np


def half_walks(n):
    """Exactly the simple half-walks that start east."""
    endpoints, axes, words, reverse, interiors = [], [], [], [], []
    path=[(0,0),(1,0)]
    occupied=set(path)

    def next_step(x,y,axis,word,rev,turn,remaining):
        if remaining==0:
            endpoints.append((x,y))
            axes.append(axis)
            words.append(word)
            reverse.append(rev)
            interiors.append(path[1:-1])
            return
        for change in range(2-turn):
            new_axis=axis^change
            if new_axis==0:
                nxt=(x+1-2*(y&1),y)
            else:
                nxt=(x,y+1-2*(x&1))
            if nxt in occupied:
                continue
            number_of_turn_bits=n-remaining-1
            path.append(nxt)
            occupied.add(nxt)
            next_step(*nxt,new_axis,(word<<1)|change,rev|(change<<number_of_turn_bits),change,remaining-1)
            occupied.remove(nxt)
            path.pop()

    next_step(1,0,0,0,0,0,n-1)
    return (np.asarray(endpoints,dtype=np.int32), np.asarray(axes,dtype=np.uint8),
            np.asarray(words,dtype=np.uint64),np.asarray(reverse,dtype=np.uint64),
            np.asarray(interiors,dtype=np.int32))


def support_masks(points,n):
    side=2*n+1
    size=(side*side+63)//64
    masks=np.zeros((len(points),size),dtype=np.uint64)
    indices=(points[:,:,0]+n)*side+(points[:,:,1]+n)
    np.bitwise_or.at(masks,(np.arange(len(points))[:,None],indices>>6),
                     np.uint64(1) << (indices&63).astype(np.uint64))
    return masks


def closure_words(n, prefix=None):
    end, axes, code, reverse, interiors=half_walks(n)
    masks=support_masks(interiors,n)

    def groups(endpoints):
        book={}
        for i,(x,y) in enumerate(endpoints.tolist()):
            book.setdefault((x,y),[]).append(i)
        return book

    first=groups(end)
    if prefix is not None:
        head, length=prefix
        starts=(code>>(n-1-length))==head
        first={key:[i for i in ids if starts[i]] for key,ids in first.items()}
    positive=[]
    for turn in (0,1):
        points=-interiors[:,:,::(-1 if turn else 1)]
        endpoints=-end[:,::(-1 if turn else 1)]
        back=support_masks(points,n)
        reverse_index=groups(endpoints)
        for vertex,indices in first.items():
            if vertex not in reverse_index:
                continue
            rhs=np.asarray(reverse_index[vertex])
            for start in range(0,len(indices),max(1,50000//len(rhs))):
                lhs=np.asarray(indices[start:start+max(1,50000//len(rhs))])
                different=axes[lhs,None]!=(axes[rhs]^turn)[None,:]
                forbidden=different & (((code[lhs,None]|code[rhs][None,:])&1)!=0)
                allowed=~forbidden
                for w in range(masks.shape[1]):
                    allowed&=(masks[lhs,w,None]&back[None,rhs,w])==0
                    if not np.any(allowed):
                        break
                i,j=np.nonzero(allowed)
                if len(i):
                    w=(code[lhs[i]]<<n)|(different[i,j].astype(np.uint64)<<(n-1))|reverse[rhs[j]]
                    positive.append(w)
    return np.unique(np.concatenate(positive)) if positive else np.empty(0,dtype=np.uint64)


def prefixes(w):
    x=w>>1
    mask=np.empty(len(x),dtype=bool)
    if len(x):
        mask[0]=True
        mask[1:]=x[1:]!=x[:-1]
    return x[mask]


def build_automaton(words):
    last=max(words)
    levels=[None]*(last+1)
    levels[last]=words[last]
    for d in range(last-1,-1,-1):
        value=prefixes(levels[d+1])
        levels[d]=np.union1d(value,words[d]) if d in words else value

    offsets=[1]
    for level in levels:
        offsets.append(offsets[-1]+len(level))
    size=offsets[-2]
    assert size<1<<32
    print("DFA rows",size,flush=True)
    edges=np.zeros((size,2),dtype=np.uint32)
    failure=np.ones(1,dtype=np.uint32)
    for d,w in enumerate(levels):
        start,stop=offsets[d:d+2]
        if d==0:
            edges[start:stop]=1
        else:
            edges[start:stop]=edges[failure]
        future=levels[d+1]
        idx=np.searchsorted(w,future>>1)
        letter=(future&1).astype(np.intp)
        if d==last-1:
            edges[start+idx,letter]=0
            break
        fallback=edges[start+idx,letter]
        if d+1 in words:
            banned=words[d+1]
            hits=np.searchsorted(banned,future)
            forbidden=(hits<len(banned))&(banned[np.minimum(hits,len(banned)-1)]==future)
            fallback[forbidden]=0
        allowed=fallback!=0
        child=np.arange(stop,offsets[d+2],dtype=np.uint32)
        child[~allowed]=0
        edges[start+idx,letter]=child
        failure=fallback
        levels[d]=None
        if d%10==0:
            print("DFA depth",d,flush=True)
    return edges


def weights_proof(edges,rate,attempts=180):
    start=monotonic()
    weights=np.full(len(edges),1<<24,dtype=np.uint32)
    weights[0]=0
    following=np.empty_like(weights)
    a,b=rate.numerator,rate.denominator
    assert a>0 and (a+2*b)*(1<<32) < 1<<62
    block_size=1<<21
    for n in range(attempts+1):
        maximum=0
        for first in range(0,len(weights),block_size):
            batch=slice(first,first+block_size)
            total=weights[edges[batch,0]].astype(np.int64)
            total+=weights[edges[batch,1]]
            total*=b
            maximum=max(maximum,int(np.max(total-a*weights[batch].astype(np.int64))))
            total+=a-1
            total//=a
            assert total.max() < 1<<32
            np.maximum(1,total,out=total)
            following[batch]=total
        if n%8==0 or maximum==0:
            print("step",n,"residual",maximum,"seconds",round(monotonic()-start,2),flush=True)
        if maximum==0:
            return n
        following[0]=0
        weights,following=following,weights
    return None



def main():
    words = {2: np.asarray([3], dtype=np.uint64)}
    for n in range(6, 25, 2):
        value = closure_words(n)
        if len(value):
            words[2*n-1] = value
        print("Forbidden words of length", 2*n-1, len(value), flush=True)
    if True:
        value = closure_words(26, (4, 5))
        if len(value):
            words[51] = value
        print("Forbidden words of length", 51, len(value), flush=True)
    edges = build_automaton(words)
    del words
    rate = Fraction('1.5858')
    if weights_proof(edges, rate) is None:
        raise ArithmeticError("The exact row inequalities did not all pass")
    print(json.dumps({"interval": ["2.538", str(rate**4-1)]}))


if __name__ == "__main__":
    main()
