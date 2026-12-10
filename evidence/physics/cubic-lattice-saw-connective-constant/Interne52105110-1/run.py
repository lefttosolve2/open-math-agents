"""Cubic self-avoiding walks with an additional nearby visited site outside the suffix."""
import json
import sys
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["OMP_NUM_THREADS"]="1"
import numpy as np

STEPS=np.array([1,-1,64,-64,4096,-4096],dtype=np.int32)
CENTER=32*(1+64+4096)
grid=np.arange(64**3,dtype=np.int32)
DIST=(abs(grid%64-32)+abs(grid//64%64-32)+abs(grid//4096-32)).astype(np.int8)
BATCH=24000
MEMORY=int(sys.argv[1]) if len(sys.argv)>1 else 16

def walk(code,m):
    p=np.zeros(len(code),dtype=np.int32)
    yield p,None
    for level in range(m):
        direction=((code>>(3*(m-1-level)))&7).astype(np.int8)-1
        p=p+STEPS[direction]
        yield p,direction

def all_states():
    groups=[np.array([1],dtype=np.uint64)]
    for m in range(MEMORY):
        new=[]
        for start in range(0,len(groups[-1]),BATCH):
            codes=groups[-1][start:start+BATCH]
            loc=list(walk(codes,m))
            y=loc[-1][0][:,None]+STEPS
            valid=(m+1+DIST[CENTER+y]<=MEMORY)
            maximum=np.full(len(codes),-1,dtype=np.int8)
            for old,d in loc:
                valid&=(y!=old[:,None])
                if d is not None:maximum=np.maximum(maximum,d//2)
            dirs=np.arange(6,dtype=np.int8)
            valid&=((dirs//2<=maximum[:,None])|(dirs==2*(maximum[:,None]+1)))
            i,d=np.nonzero(valid)
            new.append(codes[i]*8+(d.astype(np.uint64)+1))
        next_group=np.concatenate(new)
        if not len(next_group):break
        groups.append(next_group)
    sizes=list(map(len,groups))
    return np.concatenate(groups),sizes

def transforms_table():
    transforms=np.empty((6,6),dtype=np.uint64)
    for d in range(6):
        axis=(d^1)//2
        order=[axis]+[i for i in range(3) if i!=axis]
        for old in range(6):
            sign=(old%2)^((d^1)%2 if old//2==axis else 0)
            transforms[d,old]=1+2*order.index(old//2)+sign
    return transforms

TRANSFORMS=transforms_table()
OFFSETS=sorted(((x,y,z) for x in range(-3,4) for y in range(-3,4) for z in range(-3,4)
                if (0<abs(x)+abs(y)+abs(z)<=2 or (abs(x)+abs(y)+abs(z)==3 and True))),key=lambda q:(sum(map(abs,q)),q[2],q[1],q[0]))
XYZ=[x+64*y+4096*z for x,y,z in OFFSETS]
norm_id={v:i+1 for i,v in enumerate(XYZ)}
INDEX=np.zeros((6,64**3),dtype=np.uint8)
for d in range(6):
    transformed=STEPS[TRANSFORMS[d,[0,2,4]].astype(int)-1]
    for (x,y,z),pos in zip(OFFSETS,XYZ):
        image=int(x*transformed[0]+y*transformed[1]+z*transformed[2])
        INDEX[d,CENTER+pos]=norm_id[image]
PREVIOUS=np.array([[0 if not e else INDEX[d,CENTER+XYZ[e-1]-STEPS[d]]
                    for d in range(6)] for e in range(1+len(XYZ))],dtype=np.uint8)
FORBID=np.array([norm_id[int(y)] for y in STEPS],dtype=np.uint8)
directions=np.arange(1,6)

def base_graph(states,sizes):
    edges=np.zeros((len(states),5),dtype=np.uint32)
    dropped=np.zeros(edges.shape,dtype=np.uint8)
    offset=0
    for m,size in enumerate(sizes):
        for begin in range(offset,offset+size,BATCH):
            codes=states[begin:min(begin+BATCH,offset+size)]
            dest=np.full((len(codes),5),9,dtype=np.uint64)
            raw=dest.copy()
            valid=np.ones(dest.shape,dtype=bool)
            best=np.full(dest.shape,255,dtype=np.uint8)
            for h,(v,old) in enumerate(walk(codes,m)):
                if old is None:continue
                disp=v[:,None]-STEPS[1:]
                valid&=(disp!=0)
                raw=raw*8+TRANSFORMS[1:,old].T
                kept=(h+1+DIST[CENTER+disp]<=MEMORY)
                np.copyto(dest,raw,where=kept)
                if h+4>MEMORY:
                    labels=INDEX[directions,CENTER+disp]
                    np.minimum(best,labels,out=best,where=(~kept)&(labels>0))
            idx=np.searchsorted(states,dest[valid])
            assert np.array_equal(states[idx],dest[valid])
            block=edges[begin:begin+len(codes)]
            block[valid]=idx.astype(np.uint32)+1
            best[best==255]=0
            dropped[begin:begin+len(codes)]=best
        offset+=size
    return edges,dropped


def visible_sites(states,sizes):
    # Bit j is set if position j can be reached along a shortest path from
    # the tip without visiting a vertex in the retained suffix.
    ids={q:i+1 for i,q in enumerate(OFFSETS)}
    predecessors=[]
    for (x,y,z) in OFFSETS:
        ps=[]
        for axis,v in enumerate((x,y,z)):
            if v:
                q=[x,y,z];q[axis]-=1 if v>0 else -1
                ps.append(ids.get(tuple(q),0))
        predecessors.append(sum(1<<j for j in ps))
    labels=np.zeros(64**3,dtype=np.uint64)
    for j,q in enumerate(XYZ,1):labels[CENTER+q]=np.uint64(1<<j)
    valid=np.zeros(len(states)+1,dtype=np.uint64);offset=0
    for m,size in enumerate(sizes):
        for begin in range(offset,offset+size,BATCH):
            codes=states[begin:min(begin+BATCH,offset+size)]
            occupied=np.zeros(len(codes),dtype=np.uint64)
            for loc,d in walk(codes,m):
                if d is not None:occupied|=labels[CENTER+loc]
            reach=np.ones(len(codes),dtype=np.uint64)
            for j,ps in enumerate(predecessors,1):
                bit=np.uint64(1<<j)
                ok=((reach&np.uint64(ps))!=0)&((occupied&bit)==0)
                reach|=ok.astype(np.uint64)*bit
            valid[begin+1:begin+1+len(codes)]=reach
        offset+=size
    return valid

def filter_sites(next_id,extra,visible):
    allowed=(visible[next_id]>>extra.astype(np.uint64))&np.uint64(1)
    return extra*allowed.astype(np.uint8)

def next_extra(parent,tags,edges,dropped,visible):
    next_id=edges[parent]
    extra=dropped[parent].copy()
    old=filter_sites(next_id,PREVIOUS[tags,1:],visible)
    np.copyto(extra,old,where=(old>0)&((extra==0)|(old<extra)))
    valid=(next_id!=0)&(tags[:,None]!=FORBID[1:])
    return valid,next_id,extra

def ext_graph(states,sizes):
    base,drop=base_graph(states,sizes)
    n=len(states)
    visible=visible_sites(states,sizes)
    for start in range(0,n,100000):
        drop[start:start+100000]=filter_sites(base[start:start+100000],drop[start:start+100000],visible)
    del states
    seen=np.zeros(n,dtype=np.uint64)
    added=[]
    def discover(keys):
        if not len(keys):return
        fresh=np.unique(keys)
        ids=fresh>>6;labels=(fresh&63).astype(np.uint64)
        bits=np.uint64(1)<<labels
        ok=(seen[ids]&bits)==0
        if ok.any():
            np.bitwise_or.at(seen,ids[ok],bits[ok]);added.append(fresh[ok])
    for start in range(0,n,100000):
        tg=drop[start:start+100000];targets=base[start:start+100000]
        ok=(tg>0)&(targets>0)
        discover((targets[ok]-1)*64+tg[ok])
    while added:
        front=np.concatenate(added);added=[]
        for start in range(0,len(front),100000):
            part=front[start:start+100000]
            ok,target,e=next_extra(part>>6,part&63,base,drop,visible)
            ok&=(e>0)
            discover((target[ok]-1)*64+e[ok])
    del added
    counts=np.bitwise_count(seen)
    offsets=np.empty(n+1,dtype=np.uint32);offsets[0]=0
    np.cumsum(counts,dtype=np.uint32,out=offsets[1:])
    del counts
    total=n+int(offsets[-1])
    assert total < 2**32-1
    print('reachable',n,total-n,total,flush=True)
    graph=np.zeros((total+1,5),dtype=np.uint32)
    def store(begin,target,e):
        used=(target>0)&(e>0)
        parent=target[used]-1
        bits=np.left_shift(np.uint64(1),e[used].astype(np.uint64))
        assert np.all(seen[parent]&bits)
        ranks=np.bitwise_count(seen[parent]&(bits-np.uint64(1)))
        target[used]=offsets[parent]+ranks+n+1
        graph[begin:begin+len(target)]=target
    for start in range(0,n,60000):
        store(1+start,base[start:start+60000].copy(),drop[start:start+60000])
    bitcols=np.uint64(1)<<np.arange(1,1+len(XYZ),dtype=np.uint64)
    for start in range(0,n,6000):
        rows,cols=np.nonzero(seen[start:start+6000,None]&bitcols)
        parents=rows+start;tags=cols+1
        ok,target,e=next_extra(parents,tags,base,drop,visible)
        target[~ok]=0
        store(n+1+int(offsets[start]),target,e)
    return graph

def main():
    edges=ext_graph(*all_states())
    # Each entry is a labelled continuation. Index zero is a zero-weight sentinel.
    v=np.ones(len(edges),dtype=np.float32);v[0]=0
    nxt=np.zeros_like(v)
    for iteration in range(65):
        for start in range(1,len(v),90000):
            e=edges[start:start+90000]
            nxt[start:start+len(e)]=v[e].sum(axis=1)
        nxt[1]=6*v[2]
        nxt[1:]/=nxt.max();nxt[1:]+=1e-10
        v,nxt=nxt,v
    del nxt
    v*=10**9;witness=v.astype(np.uint32);witness+=1;witness[0]=0
    del v
    assert witness[1:].min()>0 and witness.max()<2*10**9
    upper=0
    for start in range(1,len(witness),90000):
        e=edges[start:start+90000];w=witness[start:start+len(e)]
        s=witness[e].sum(axis=1,dtype=np.uint64)
        if start==1:s[0]=6*int(witness[2])
        # Six terms times a 10^8 denominator cannot overflow uint64.
        upper=max(upper,int(((s*10**8+w-1)//w).max()))
    print(json.dumps({'states':len(witness)-1,'labelled_edges':int(np.count_nonzero(edges))+1,
                      'memory':MEMORY,'all_rows_checked':True}))
    print(json.dumps({'interval':['3',f'{upper}/100000000']}))
if __name__=='__main__':main()
