"""Exact finite bridge-language certificate. All weights are nonnegative."""
from fractions import Fraction
import json
import os
import sys

for variable in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[variable] = "3"

import numpy as np

Z = Fraction(250, 657)
S = 1 << 44                       # scale used for frontier vectors
D = 1 << 28                       # scale used for seam dot products
BASE, HALF, GAPS = 14, 13, 60
HEIGHT, MARGIN = 120, 68
WIDE = max(2*HEIGHT, 2*MARGIN + 2*GAPS + 1)
MAXINT = (1 << 63) - 1

def balanced(n):
    """Balanced parenthesis words with vacancies, least significant trit first."""
    layers = {0: np.zeros(1, dtype=np.int64)}
    for i in range(n):
        new = {}
        for height, codes in layers.items():
            for digit, delta in ((0,0), (1,1), (2,-1)):
                h = height + delta
                if 0 <= h <= n-i-1:
                    new.setdefault(h, []).append(codes + digit*3**i)
        layers = {h: np.concatenate(parts) for h, parts in new.items()}
    return np.sort(layers[0])

class Transfer:
    """Cut through the two side rays and a rectangular strip, with one kink."""
    def __init__(self, width):
        self.width = width
        n = width + 3
        s = balanced(n)
        self.size = len(s)
        idx = np.arange(len(s), dtype=np.int32)
        digit = [((s//3**j)%3).astype(np.int8) for j in range(n)]
        height = np.cumsum(np.stack(digit)==1, axis=0, dtype=np.int8)
        height -= np.cumsum(np.stack(digit)==2, axis=0, dtype=np.int8)
        def ids(c):
            pos = np.searchsorted(s, c)
            assert np.all(s[pos] == c)
            return pos.astype(np.int32)
        self.start = int(ids(1+2*3**(n-1)))
        self.entry = idx[digit[1]==0]
        turns = idx[(digit[1]==0) & (digit[0]!=0)]
        self.turn = turns, ids(s[turns]+2)
        self.blocks = []
        # Digits 1 and 2 open and close the noncrossing path pairing.
        # Blocks 1..width are vertices. The last block acts on the right ray.
        for i in range(1,width+2):
            a,b = digit[i],digit[i+1]
            zero = idx[(a==0)&(b==0)]
            pair = ids(s[zero]+7*3**i)
            u = idx[(a!=0)&(b==0)]
            v = ids(s[u]+2*3**i*a[u].astype(np.int64))
            g = idx[(a!=0)&(b!=0)&((a!=1)|(b!=2))]
            merged = s[g] - 3**i*a[g].astype(np.int64) - 3**(i+1)*b[g].astype(np.int64)
            # Joining two opening stubs reverses the nearer matching closer.
            mask = (a[g]==1)&(b[g]==1)
            for j in range(i+2,n):
                hit = mask & (height[j,g]==height[i,g])
                merged[hit] -= 3**j
                mask &= ~hit
            assert not mask.any()
            # The mirror operation changes the matching opener into a closer.
            mask = (a[g]==2)&(b[g]==2)
            for j in range(i-1,-1,-1):
                hit = mask & ((height[j-1,g] if j else 0)==height[i,g])
                merged[hit] += 3**j
                mask &= ~hit
            assert not mask.any()
            join = ids(merged)
            # This bound controls additions into any single output word.
            if len(join):
                assert int(np.bincount(join).max()) < 100
            done = int(ids(7*3**i))
            self.blocks.append((zero,pair,u,v,g,join,done))
        t = width+1
        extra = idx[(digit[t]!=0)&(digit[t+1]==0)]
        self.extra = extra, ids(s[extra]+2*3**t*digit[t][extra].astype(np.int64))
        end = idx[digit[-2]==0]
        middle = (s[end]//3)%(3**width)
        self.shift = end, ids(s[end]+6*middle)

    def guard(self,v):
        # Covers a weight multiplication and all fan-in at one vertex/boundary.
        assert int(v.max()) < MAXINT//max(512,2*Z.numerator)

    def left(self,v,rev):
        a,b = self.turn
        n = np.zeros_like(v)
        n[self.entry] = v[self.entry]
        if rev:
            n[a] += v[b]
        else:
            n[b] += v[a]
        return n

    def row(self,v,upper,kind,rev=False,finish=False):
        """kind is 'free' (one right terminal), 'still', or 'event' (one toggle)."""
        # e,f move the vacant horizontal frontier position from the end
        # of a finished row to the beginning of its successor.
        e,f = self.shift
        g,join,done = self.blocks[-1][-3:]
        x,y = self.extra
        rounding = (Z.denominator-1) if upper else 0
        unit_weight = (S*Z.numerator+rounding)//Z.denominator
        assert kind in ('still', 'event', 'free')
        terminal = 0
        self.guard(v)
        if rev:
            rr = np.zeros_like(v)
            rr[e] = v[f]
            n = rr.copy() if kind != 'event' else np.zeros_like(v)
            if kind != 'still':
                n[g] += rr[join]
                if kind=='event':
                    n[x] += rr[y]
                if finish:
                    n[done] += S
            v=n
        else:
            v=self.left(v,False)
        order = range(self.width-1,-1,-1) if rev else range(self.width)
        for i in order:
            zero,pair,u,t,g,join,done = self.blocks[i]
            self.guard(v)
            weighted = (v*Z.numerator+rounding)//Z.denominator
            n = np.zeros_like(v)
            n[zero] = v[zero]
            if rev:
                n[zero] += weighted[pair]
                n[g] = weighted[join]
                if finish and kind!='event':
                    n[done] += unit_weight
            else:
                n[pair] = weighted[zero]
                np.add.at(n,join,weighted[g])
                if finish and kind!='event':
                    terminal += int(weighted[done])
            n[u] = n[t] = weighted[u]+weighted[t]
            v=n
        self.guard(v)
        if rev:
            return self.left(v,True),0
        g,join,done = self.blocks[-1][-3:]
        n = v.copy() if kind!='event' else np.zeros_like(v)
        if kind!='still':
            np.add.at(n,join,v[g])
            if kind=='event':
                n[y] += v[x]
            if finish:
                terminal += int(v[done])
        out = np.zeros_like(v)
        out[f] = n[e]
        return out,terminal

    def seed(self):
        """Initial exterior U-shaped connection below the lowest box row."""
        v=np.zeros(self.size,dtype=np.int64)
        v[self.start]=S
        return v

    def bridges(self,upper,heights):
        """B_w(h), modulo vertical translation by fixing the highest visited row."""
        v=self.seed()
        result={}
        for h in range(1,max(heights)+1):
            v,value=self.row(v,upper,'free',finish=h in heights)
            if h in heights:
                result[h]=Fraction(value,S)
        return result

    def ports(self,upper):
        """Three-port table A_w(a,b) scaled by D squared."""
        # The bottom and top events are separated from the middle event by
        # a and b rows. Contract from each end to reuse work for every pair.
        left=self.seed()
        right=np.zeros_like(left)
        for _ in range(MARGIN):
            left=self.row(left,upper,'still')[0]
            right=self.row(right,upper,'still',True,True)[0]
        left=self.row(left,upper,'event')[0]
        right=self.row(right,upper,'event',True,True)[0]
        ls,rs=[],[]
        step=S//D
        bias=step-1 if upper else 0
        for gap in range(1,GAPS+1):
            mid=self.row(left,upper,'event')[0]
            ls.append((mid[self.entry]+bias)//step)
            rs.append((right[self.entry]+bias)//step)
            if gap!=GAPS:
                left=self.row(left,upper,'still')[0]
                right=self.row(right,upper,'still',True)[0]
        a,b=np.stack(ls),np.stack(rs)
        active=(a.max(axis=0)!=0)&(b.max(axis=0)!=0)
        a,b=a[:,active],b[:,active]
        # For nonnegative terms sum a_i*b_i <= sum a_i * max b_i.
        # Split before multiplying if the bound exceeds signed int64.
        result=np.zeros((GAPS,GAPS),dtype=object)
        def product(a,b):
            n=a.shape[1]
            if not n:
                return
            amax=int(a.max())
            bmax=int(b.max())
            if n*amax <= MAXINT and int(a.sum(axis=1).max())*bmax <= MAXINT:
                result[:] += (a@b.T).astype(object)
            else:
                assert n>1
                m=n//2
                product(a[:,:m],b[:,:m])
                product(a[:,m:],b[:,m:])
        product(a,b)
        return result

def extra_columns(matrix):
    """Add one column with three disjoint vertical intervals, shifts at most 4."""
    d=Z.denominator
    p=Z.numerator
    out=np.zeros_like(matrix)
    size=len(matrix)
    a,b=np.indices(matrix.shape)+1
    for u in range(-4,5):
        for v in range(-4,5):
            for t in range(-4,5):
                aa=a+v-u
                bb=b+t-v
                ok=(max(0,u)<a+min(0,v))&(max(0,v)<b+min(0,t))
                ok &= (aa>=1)&(aa<=size)&(bb>=1)&(bb<=size)
                length=3+abs(u)+abs(v)+abs(t)
                out[ok]+=(matrix[aa[ok]-1,bb[ok]-1]*p**length)//d**length
    return out

def main():
    low_b,high_b,low_i,high_i={},{},{},{}
    low_ports, high_ports={},{}
    q=[Fraction(1)]
    for w in range(1,BASE+1):
        tr=Transfer(w)
        low_b[w]=tr.bridges(False,[HEIGHT])[HEIGHT]
        if w < BASE:
            heights = [HEIGHT, WIDE] if w < HALF else [HEIGHT]
            up = tr.bridges(True, heights)
            high_b[w] = up[HEIGHT]
            # The empty suffix has weight one. These coefficients bound the
            # aggregate charge against each irreducible prefix by one.
            price = 1 - sum(q[w-j] * high_b[j] for j in range(1, w+1))
            assert price > 0
            q.append(price)
        if w < HALF:
            # Concatenation of two height-HEIGHT factors has height <= WIDE.
            low_i[w]=max(0,low_b[w]-sum(high_i[j]*high_b[w-j] for j in range(1,w)))
            high_i[w]=up[WIDE]-sum(low_i[j]*low_b[w-j] for j in range(1,w))
            assert 0 <= low_i[w] <= high_i[w]
        if w <= HALF:
            lo=tr.ports(False)
            if w < HALF:
                high_ports[w]=tr.ports(True)
            for j in range(1,w):
                # A first single-edge cut leaves an ordinary irreducible
                # prefix and a suffix with the same three prescribed ports.
                h=high_i[j]
                lo-=(high_ports[w-j]*h.numerator+h.denominator-1)//h.denominator
            low_ports[w]=np.maximum(lo,0)
        print('width',w,'states',tr.size, file=sys.stderr,flush=True)
        del tr
    mass=sum(q[BASE-j]*low_b[j] for j in range(1,BASE+1))
    def receipt(label,value):
        print(label, (value.numerator*10**9)//value.denominator, '/ 1000000000', file=sys.stderr, flush=True)
    receipt('spans 1..14 mass >=',mass)
    for w in range(BASE+1,2*HALF+1):
        m=max(int((low_ports[l]*low_ports[w-l].T).sum())
              for l in range(max(1,w-HALF),min(HALF,w-1)+1))
        mass+=Fraction(2*m,D**4)
    receipt('spans 1..26 mass >=',mass)
    ext=low_ports[HALF].T
    for _ in range(16):
        ext=extra_columns(ext)
        mass+=Fraction(2*int((low_ports[HALF]*ext).sum()),D**4)
    # Round the mass down solely for a small independently readable receipt.
    scaled=(mass.numerator*10**9)//mass.denominator
    print('irreducible mass >=',scaled,'/ 1000000000',file=sys.stderr)
    assert scaled > 10**9
    print(json.dumps({'interval':[str(1/Z),'2662343/1000000']}))
if __name__=='__main__':
    main()
