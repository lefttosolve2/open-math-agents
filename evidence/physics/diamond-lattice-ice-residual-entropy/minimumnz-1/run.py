"""Certified lower bound on the cubic-ice configuration constant."""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
import json
import sys
import numpy as np


MAX_LENGTH = 26
SHORT_LENGTH = 14


def require(condition,message):
    if not condition:
        raise ValueError(message)


def graph(limit):
    """Diamond adjacency, with edge colors 0 through 3."""
    radius = limit//2+2
    side = 2*radius+1
    offset = 2*(radius+side*(radius+side*radius))
    increments = (1,3,2*side+1,2*side*side+1)
    adjacency = []
    for z in range(-radius,radius+1):
        for y in range(-radius,radius+1):
            for x in range(-radius,radius+1):
                a = len(adjacency)
                adjacency.append(tuple(a+delta if coord < radius else -1
                                       for coord,delta in zip((0,x,y,z),increments)))
                b = len(adjacency)
                adjacency.append(tuple(b-delta if coord > -radius else -1
                                       for coord,delta in zip((0,x,y,z),increments)))
    return adjacency,offset


def fixed_edge_trails(limit):
    """Enumerate closed trails anchored at the directed color-zero edge.

    Reserve the last edge as color one. Color symmetry multiplies the
    resulting counts by three. The two fixed edges are premarked.
    """
    adjacency, root = graph(limit)
    first,target = adjacency[root][:2]
    blocked = {(root,first),(first,root),(root,target),(target,root)}
    distance = bytearray([limit+1])*len(adjacency)
    distance[target] = 0
    queue = deque([target])
    while queue:
        u = queue.popleft()
        d = distance[u]+1
        if d > limit:
            continue
        for v in adjacency[u]:
            if v >= 0 and distance[v] == limit+1 and (u,v) not in blocked:
                distance[v] = d
                queue.append(v)

    used = bytearray(len(adjacency))
    used[root],used[first],used[target] = 3,1,2
    counts = [[0]*(limit+1) for _ in range(limit+1)]
    last = limit-1

    def walk(u,n,distinct):
        if u == target:
            counts[n+1][distinct] += 1
            if n+6 > last:
                return
        n += 1
        remaining = last-n
        occupied = used[u]
        for k,v in enumerate(adjacency[u]):
            color = 1<<k
            if occupied & color or v < 0 or distance[v] > remaining:
                continue
            old = used[v]
            used[u] = occupied|color
            used[v] = old|color
            walk(v,n,distinct+(old==0))
            used[v] = old
        used[u] = occupied

    walk(first,1,3)
    return {(n,v):3*k for n,row in enumerate(counts) for v,k in enumerate(row) if k}


def split_trails(limit,tail_depth=10):
    """Join a long prefix to short edge-simple suffixes at a fixed depth."""
    adjacency,root = graph(limit)
    first,target = adjacency[root][:2]
    blocked = {(root,first),(first,root),(root,target),(target,root)}
    # Enumerate the ball of possible suffix vertices with fixed edges removed.
    distance = {target:0}
    queue = deque([target])
    while queue:
        u = queue.popleft()
        if distance[u] == tail_depth:
            continue
        for v in adjacency[u]:
            if v >= 0 and v not in distance and (u,v) not in blocked:
                distance[v] = distance[u]+1
                queue.append(v)
    vbits = [0]*len(adjacency)
    for j,i in enumerate(distance):
        vbits[i] = 1<<j
    edge_map = {}
    ebits = []
    for u,row in enumerate(adjacency):
        bits = []
        for v in row:
            if u in distance and v in distance and (u,v) not in blocked:
                edge = (min(u,v),max(u,v))
                if edge not in edge_map:
                    edge_map[edge] = 1<<len(edge_map)
                bits.append(edge_map[edge])
            else:
                bits.append(0)
        ebits.append(tuple(bits))
    suffixes = [[] for _ in adjacency]

    def reverse(u,n,edges,vertices):
        suffixes[u].append((n,edges,vertices))
        if n==tail_depth:
            return
        for k,v in enumerate(adjacency[u]):
            bit=ebits[u][k]
            if bit and not edges & bit:
                reverse(v,n+1,edges|bit,vertices|vbits[v])

    reverse(target,0,0,vbits[target])
    active_edges = [0]*len(adjacency)
    active_vertices = [0]*len(adjacency)
    for i,paths in enumerate(suffixes):
        for n,e,v in paths:
            active_edges[i] |= e
            active_vertices[i] |= v

    @lru_cache(maxsize=150000)
    def admissible(u,occupied,visited):
        counts = Counter()
        for n,e,v in suffixes[u]:
            if not occupied & e:
                counts[n,(v & ~visited).bit_count()] += 1
        return tuple((n,d,k) for (n,d),k in counts.items())

    # Full distances are used only for pruning prefixes before the split.
    dist = bytearray([limit+1])*len(adjacency)
    dist[target] = 0
    queue = deque([target])
    while queue:
        u=queue.popleft()
        d=dist[u]+1
        if d>limit:
            continue
        for v in adjacency[u]:
            if v>=0 and dist[v]==limit+1 and (u,v) not in blocked:
                dist[v]=d
                queue.append(v)

    used = bytearray(len(adjacency))
    used[root],used[first],used[target] = 3,1,2
    counts = [[0]*(limit+1) for _ in range(limit+1)]
    last=limit-1
    split=last-tail_depth

    def walk(u,n,distinct,edges,vertices):
        if n==split:
            for extra,d,k in admissible(u,edges&active_edges[u],vertices&active_vertices[u]):
                counts[n+extra+1][distinct+d] += k
            return
        if u==target:
            counts[n+1][distinct] += 1
            if n+6>last:
                return
        n+=1
        remaining=last-n
        occupied=used[u]
        for k,v in enumerate(adjacency[u]):
            color=1<<k
            if occupied&color or v<0 or dist[v]>remaining:
                continue
            old=used[v]
            used[u]=occupied|color
            used[v]=old|color
            walk(v,n,distinct+(old==0),edges|ebits[u][k],vertices|vbits[v])
            used[v]=old
        used[u]=occupied

    walk(first,1,3,0,vbits[root]|vbits[first]|vbits[target])
    print("suffix cache",admissible.cache_info(),file=sys.stderr,flush=True)
    return {(n,v):3*k for n,row in enumerate(counts) for v,k in enumerate(row) if k}


def rooted_short_cycles(limit):
    """Unoriented simple cycles through a single vertex as edge sets."""
    neighbors,root = graph(limit)
    vertex = {root}
    path = []
    cycles = {}
    for firstcolor,first in enumerate(neighbors[root]):
        vertex.add(first)
        path.append((root,first))

        def walk(u):
            for k,v in enumerate(neighbors[u]):
                if v == root:
                    if len(path)>=5 and firstcolor<k:
                        edge = (min(u,v),max(u,v))
                        cycle = frozenset([*path,edge])
                        require(cycle not in cycles,"repeated cycle representative")
                        cycles[cycle] = len(path)+1
                elif v >= 0 and v not in vertex and len(path)+1 < limit:
                    vertex.add(v)
                    path.append((min(u,v),max(u,v)))
                    walk(v)
                    path.pop()
                    vertex.remove(v)

        walk(first)
        path.pop()
        vertex.remove(first)
    return cycles,root,neighbors[root]


def log3_below():
    return 2*sum((Fraction(1,2)**(2*j+1)/(2*j+1) for j in range(14)),Fraction())


def exp_below(x):
    s=t=Fraction(1)
    for j in range(1,9):
        t *= x/j
        s += t
    return s


def bound(counts,short_length):
    F = Fraction
    mass = Counter()
    for (length,vertices),n in counts.items():
        mass[length] += F(2*n,length*3**vertices)
    total = sum(mass.values(),F())
    edge_mass = sum((F(n,3**vertices)
                     for (_,vertices),n in counts.items()),F())
    cycles,root,adjacent = rooted_short_cycles(short_length)
    incidence = {(min(root,u),max(root,u)):1<<k for k,u in enumerate(adjacent)}
    labels = {}
    at_edge = defaultdict(list)
    at_vertex = defaultdict(list)
    for cycle,length in cycles.items():
        bits = colors = 0
        for edge in cycle:
            if edge not in labels:
                labels[edge] = 1<<len(labels)
            bits |= labels[edge]
            colors |= incidence.get(edge,0)
        require(colors.bit_count()==2,"root must use two incidences")
        at_vertex[colors,length].append(bits)
        if colors & 1:
            at_edge[length].append(bits)
    require(all(len(at_edge[l])==counts[l,l] for l in range(6,short_length+1,2)),
            "short-cycle enumeration disagrees with the trail census")

    repeated = Counter()
    for l,lefts in at_edge.items():
        for r,rights in at_edge.items():
            # These are ordered pairs, including incompatible self-pairs.
            hist = [0]*(min(l,r)+1)
            for left in lefts:
                for right in rights:
                    hist[(left&right).bit_count()] += 1
            for k,n in enumerate(hist):
                if k>1 and n:
                    repeated[l,r,k] = n
    touch = Counter()
    for (colors,l),lefts in at_vertex.items():
        other = 15^colors
        if colors > other:
            continue
        # Complementary incidence types are sufficient at the root.
        # The full edge-set check rules out conflicts away from the root.
        for r in range(6,short_length+1,2):
            rights = at_vertex.get((other,r),())
            touch[l+r] += sum(not left&right for left in lefts for right in rights)

    duplicate = Counter()
    for (left,right,common),n in repeated.items():
        duplicate[left] += F(2*n*(common-1),common*3**(left+right))
    # Lower Taylor bounds for exp(-x) and its integral over t in [0,1].
    def decay(x,integral=False):
        t = F(1)
        value = t
        for j in range(1,6):
            t *= -x/j
            value += t/(j+1) if integral else t
        return max(F(),value)

    pressure = F()
    for length,weight in mass.items():
        average = length*edge_mass - duplicate[length]/weight
        require(average>=0,"negative incompatible-mass bound")
        pressure += weight*decay(average,integral=True)
    contact = sum((F(n,3**length)*decay(length*edge_mass)
                   for length,n in touch.items()),F())
    logarithm = pressure+log3_below()*contact
    require(logarithm>0,"nonpositive lower bound")
    return F(3,2)*exp_below(logarithm), (total,edge_mass,pressure,contact,logarithm)






def build_strip_tensor():
    """Exact integer count tensor M[u, eA, eB, v] for one 4-cell n2-strip of RefRef(2, 2).
    Each strip has 4 cells j in {0,1,2,3} (A_j = 2j, B_j = 2j+1) and 8 internal horizontal edges:
      (A_j, B_j) for j=0..3, plus n2-edges (B_0, A_1), (B_1, B_3), (B_2, A_3), (A_0, A_2).
    """
    edges = [
        (0, 1), (2, 3), (4, 5), (6, 7),
        (1, 2), (3, 7), (5, 6), (0, 4),
    ]
    M = np.zeros((16, 16, 16, 16), dtype=np.int64)
    for h in range(256):
        indeg = [0] * 8
        for ei, (x, y) in enumerate(edges):
            b = (h >> ei) & 1
            indeg[x] += b
            indeg[y] += 1 - b
        a_opts = [(0, 0)]
        for j in range(4):
            d = indeg[2 * j]
            nxt = []
            for eA_j in (0, 1):
                u_j = 2 - d - eA_j
                if 0 <= u_j <= 1:
                    for u_acc, eA_acc in a_opts:
                        nxt.append((u_acc | (u_j << j), eA_acc | (eA_j << j)))
            a_opts = nxt
            if not a_opts:
                break
        if not a_opts:
            continue
        b_opts = [(0, 0)]
        for j in range(4):
            d = indeg[2 * j + 1]
            nxt = []
            for eB_j in (0, 1):
                v_j = d - eB_j
                if 0 <= v_j <= 1:
                    for v_acc, eB_acc in b_opts:
                        nxt.append((v_acc | (v_j << j), eB_acc | (eB_j << j)))
            b_opts = nxt
            if not b_opts:
                break
        if not b_opts:
            continue
        for u_acc, eA_acc in a_opts:
            for v_acc, eB_acc in b_opts:
                M[u_acc, eA_acc, eB_acc, v_acc] += 1
    return M


def make_rows(matrix):
    return [(np.flatnonzero(row),row[row!=0]) for row in matrix]


def contract_rows(rows,left,exact):
    output = np.zeros((len(rows),left.shape[1]),dtype=left.dtype)
    if exact:
        weight_sum = max(sum(int(v) for v in weights) for _,weights in rows)
        require(int(left.min()) >= 0 and weight_sum*int(left.max()) < 2**63,
                "integer contraction could overflow")
    for i,(index,weights) in enumerate(rows):
        if len(index):
            output[i] = np.einsum("i,ij->j",weights,left[index])
    return output


def build_sparse_operators(M_int, dtype):
    """Build exact sparse strip contraction matrices for T = strip0 -> strip1 -> strip3 -> strip2."""
    M = M_int.astype(dtype, copy=True)
    # Strip 0: M0[x0] has shape (256, 16) mapping v0 -> (u0, eB0)
    M0 = [make_rows(np.transpose(M[:, x0, :, :], (0, 1, 2)).reshape(256, 16)) for x0 in range(16)]
    # Strip 1: M1 has shape (256, 256) mapping (eB0, v1) -> (u1, eB1) via left-multiply of transposed
    M1_T = make_rows(np.transpose(M, (0, 2, 1, 3)).reshape(256, 256))
    # Strip 3 (reversed, seam B1--B3 => eB3 = 15 ^ eB1): maps (eB1, v3) -> (u3, eA3)
    M3 = np.zeros((16, 16, 16, 16), dtype=dtype)
    for u3 in range(16):
        for eA3 in range(16):
            for eB1 in range(16):
                M3[u3, eA3, eB1, :] = M[u3, eA3, 15 ^ eB1, :]
    M3_T = make_rows(M3.reshape(256, 256))
    # Strip 2 (reversed, seam A2--A0 => eA2 = 15 ^ x0): maps (eA3, v2) -> u2
    M2_T = [make_rows(np.transpose(M[:, 15 ^ x0, :, :], (0, 1, 2)).reshape(16, 256)) for x0 in range(16)]
    return M0, M1_T, M3_T, M2_T


def apply_T_sparse(V, M0, M1_T, M3_T, M2_T, check_overflow=False):
    """Matrix-vector product (T V) via four sparse strip contractions.
    V has shape (16, 16, 16, 16) indexed by (v0, v1, v2, v3).
    """
    dtype = V.dtype
    out = np.zeros((16, 16, 16, 16), dtype=dtype)
    V_flat0 = V.reshape(16, 4096)  # (v0, v1*v2*v3)
    for x0 in range(16):
        # 1. Strip 0: (256, 16) @ (16, 4096) -> (u0, eB0, v1, v2, v3)
        W1 = contract_rows(M0[x0],V_flat0,check_overflow).reshape(16, 16, 16, 16, 16)
        # 2. Strip 1: M1_T (256, 256) @ (eB0*v1, u0*v2*v3) -> (u1, eB1, u0, v2, v3)
        W1_col = np.transpose(W1, (1, 2, 0, 3, 4)).reshape(256, 4096)
        W2 = contract_rows(M1_T,W1_col,check_overflow).reshape(16, 16, 16, 16, 16)
        # 3. Strip 3: M3_T (256, 256) @ (eB1*v3, u0*u1*v2) -> (u3, eA3, u0, u1, v2)
        W2_col = np.transpose(W2, (1, 4, 2, 0, 3)).reshape(256, 4096)
        W3 = contract_rows(M3_T,W2_col,check_overflow).reshape(16, 16, 16, 16, 16)
        # 4. Strip 2: M2_T[x0] (16, 256) @ (eA3*v2, u0*u1*u3) -> (u2, u0, u1, u3)
        W3_col = np.transpose(W3, (1, 4, 2, 3, 0)).reshape(256, 4096)
        W4 = contract_rows(M2_T[x0],W3_col,check_overflow).reshape(16, 16, 16, 16)
        if check_overflow:
            require(int(out.max())+int(W4.max()) < 2**63,"integer seam sum could overflow")
        out += np.transpose(W4, (1, 2, 0, 3))
    return out


def certified_upper():
    tensor = build_strip_tensor()
    proposals = build_sparse_operators(tensor,np.float64)
    vector = np.ones((16,16,16,16),dtype=np.float64)
    for _ in range(8):
        image = apply_T_sparse(vector,*proposals)
        vector = image/float(image.max())
    vector = np.maximum(1,np.rint(vector*10**8).astype(np.int64))
    require(int(vector.min())>=1 and int(vector.max())<=10**8,"invalid proposal")
    checked = apply_T_sparse(vector,*build_sparse_operators(tensor,np.int64),check_overflow=True)
    maximum = max(Fraction(w,v) for v,w in zip(vector.ravel().tolist(),checked.ravel().tolist()))
    denominator = 10**9
    lo,hi = 15*denominator//10,152*denominator//100
    require(Fraction(hi,denominator)**32 >= maximum,"proposal missed known bound")
    while lo+1<hi:
        middle = (lo+hi)//2
        if Fraction(middle,denominator)**32 >= maximum:
            hi = middle
        else:
            lo = middle
    print("checked 65536 transfer states, maximum exact ratio",str(maximum),file=sys.stderr,flush=True)
    return Fraction(hi,denominator)


def main():
    limit = int(sys.argv[1]) if len(sys.argv)>1 else MAX_LENGTH
    require(12<=limit<=28 and limit%2==0,"unsupported trail length")
    counts = split_trails(limit)
    require(split_trails(14)==fixed_edge_trails(14), "suffix join control")
    require(counts[(6,6)]==6 and counts[(12,11)]==144,"diamond cycle controls")
    value,diagnostics = bound(counts,SHORT_LENGTH)
    print("trail census",sorted(counts.items()),file=sys.stderr,flush=True)
    print("polymer diagnostics",tuple(map(str,diagnostics)),file=sys.stderr,flush=True)
    rounded = value*10**10
    lo = Fraction(rounded.numerator//rounded.denominator,10**10)
    require(lo > Fraction("1.5054624302"),"lower endpoint does not improve prior pending result")
    hi = certified_upper()
    require(lo < hi < Fraction("1.51835"),"invalid or unimproved interval")
    print(json.dumps({"interval":[str(lo),str(hi)]}))


if __name__ == "__main__":
    main()
