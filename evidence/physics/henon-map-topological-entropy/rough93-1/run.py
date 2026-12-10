"""Exact Lyapunov bound in recurrence coordinates for the classical Henon map.

Tarjan's SCC helper and the rational logarithm routine are adapted from
https://github.com/lefttosolve2/open-math-agents/pull/226560 .
"""
from bisect import bisect_right
import json
import math
from fractions import Fraction

import numpy as np

LOWER = "0.46469925638150"
UPPER = Fraction(1309, 2000)
EXPANSION = Fraction(19241, 10000)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)
def tarjan_scc(n, adj):
    """Iterative Tarjan SCC algorithm returning all non-trivial SCCs (size > 1 or self-loop)."""
    index = [-1] * n
    low = [0] * n
    on_stack = [False] * n
    stack = []
    sccs = []
    idx = 0
    for start in range(n):
        if index[start] != -1:
            continue
        call = [(start, 0)]
        index[start] = low[start] = idx
        idx += 1
        stack.append(start)
        on_stack[start] = True
        while call:
            u, pos = call[-1]
            if pos < len(adj[u]):
                call[-1] = (u, pos + 1)
                v = adj[u][pos]
                if index[v] == -1:
                    index[v] = low[v] = idx
                    idx += 1
                    stack.append(v)
                    on_stack[v] = True
                    call.append((v, 0))
                elif on_stack[v] and index[v] < low[u]:
                    low[u] = index[v]
            else:
                call.pop()
                if call and low[u] < low[call[-1][0]]:
                    low[call[-1][0]] = low[u]
                if low[u] == index[u]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == u:
                            break
                    if len(comp) > 1 or u in adj[u]:
                        sccs.append(comp)
    return sccs

def exact_log_upper_bound(m_cert, terms=12):
    """Exact rational upper bound on log(m_cert) for 1 < m_cert < 2 using
        log((1 + z)/(1 - z)) = 2 * sum_{k=0}^{terms-1} z^(2k+1)/(2k+1) + R_terms,
    with rigorous geometric remainder bound 0 < R_terms < 2*z^(2*terms+1) / ((2*terms+1)*(1 - z^2)).
    """
    if not (isinstance(m_cert, Fraction) and Fraction(1, 1) < m_cert < Fraction(2, 1)):
        raise RuntimeError(f"m_cert out of (1, 2): {m_cert}")
    z = (m_cert - 1) / (m_cert + 1)
    z2 = z * z
    zp = z
    total = Fraction(0, 1)
    for k in range(terms):
        total += Fraction(2, 2 * k + 1) * zp
        zp *= z2
    rem_bound = Fraction(2, 2 * terms + 1) * zp / (Fraction(1, 1) - z2)
    return total + rem_bound



def bounded_graph(levels):
    """Half-open bins of [-3/2,3/2), with a deterministic past-bin shift."""
    kept = {(0, 0)}
    for level in range(1, levels+1):
        bins = 1 << level
        q = 2*bins
        boxes = sorted((2*x+u, 2*y+v) for x,y in kept for u in range(2) for v in range(2))
        box_id = {box:i for i,box in enumerate(boxes)}
        edges = []
        for x, y in boxes:
            a = -3*bins + 6*x
            p = -3*bins + 6*y
            small_square = 0 if a <= 0 <= a+6 else min(a*a,(a+6)**2)
            large_square = max(a*a,(a+6)**2)
            lo = (25*q*q + 3*q*p - 14*large_square) // (60*q)
            hi = (25*q*q + 3*q*(p+6) - 14*small_square) // (60*q)
            edges.append([box_id[j,x] for j in range(max(0,lo),min(bins-1,hi)+1)
                          if (j,x) in box_id])
        components = tarjan_scc(len(boxes),edges)
        require(bool(components), "no recurrent spatial components")
        kept = {boxes[i] for comp in components for i in comp}
    return bins, boxes, edges, components


def refined_graph(bins, old_boxes, old_edges, old_components, factor):
    """Refine the kept boxes near the positive fixed point in both recurrence axes."""
    if factor == 1:
        cuts = [-3*bins+6*i for i in range(bins+1)]
        return 2*bins,cuts,old_boxes,old_edges,old_components
    q = 2*bins*factor
    center = Fraction(631354477,10**9)
    radius = Fraction(1,400)
    cuts = [-3*bins*factor]
    children = []
    for i in range(bins):
        left = cuts[-1]
        right = left+6*factor
        count = factor if right >= q*(center-radius) and left <= q*(center+radius) else 1
        first = len(cuts)-1
        cuts.extend(left+6*factor*j//count for j in range(1,count+1))
        children.append(range(first,first+count))
    boxes = sorted((x1,y1) for comp in old_components for u in comp
                   for x,y in (old_boxes[u],) for x1 in children[x] for y1 in children[y])
    index = {box:i for i,box in enumerate(boxes)}
    scaled = [10*q*z for z in cuts]
    edges = []
    for x,y in boxes:
        a,b = cuts[x:x+2]
        p,r = cuts[y:y+2]
        small_square = 0 if a <= 0 <= b else min(a*a,b*b)
        large_square = max(a*a,b*b)
        lo = bisect_right(scaled,10*q*q+3*q*p-14*large_square)-1
        hi = bisect_right(scaled,10*q*q+3*q*r-14*small_square)-1
        edges.append([index[j,x] for j in range(max(0,lo),min(len(cuts)-2,hi)+1)
                      if (j,x) in index])
    return q,cuts,boxes,edges,tarjan_scc(len(boxes),edges)


def active_components(q, cuts, boxes, edges, components):
    """Discard components with at most one full orbit by the difference bound."""
    active = []
    all_edges = []
    active_x = []
    for comp in components:
        xmin = min(cuts[boxes[u][0]] for u in comp)
        xmax = max(cuts[boxes[u][0]+1] for u in comp)
        if 2*xmax <= -q or 2*xmin >= q:
            continue
        indices = {u:len(active)+j for j,u in enumerate(comp)}
        active.extend(comp)
        for u in comp:
            active_x.append(boxes[u][0])
            all_edges.append([indices[v] for v in edges[u] if v in indices])
    require(bool(active) and all(all_edges), "invalid recurrent subsystem")
    return active_x, all_edges


def phase_of_angular_vector(vx, vy, d):
    """Floor of the continuous upper semicircle coordinate times d."""
    require(vy >= 0 and (vx != 0 or vy != 0), "invalid tangent lift")
    if vx >= vy:
        return d*vy//vx
    if -vx <= vy:
        return d*(2*vy-vx)//vy
    ax = -vx
    return d*(4*ax-vy)//ax


def tangent_bounds(q, cuts, active_x, d):
    """Use a fixed continuous lift on each angular sector, split at the vertical."""
    require(32 <= d <= 1024 and d % 32 == 0, "invalid tangent resolution")
    breaks = (
        list(range(0,d//4))
        + list(range(d//4,d//2,max(1,d//64)))
        + list(range(d//2,d,d//16))
        + list(range(d,3*d,d//8))
        + list(range(3*d,7*d//2,d//16))
        + list(range(7*d//2,15*d//4,max(1,d//64)))
        + list(range(15*d//4,4*d))
        + [4*d]
    )
    m = len(breaks)-1
    bucket = [0]*(4*d+1)
    for j in range(m):
        for u in range(breaks[j],breaks[j+1]):
            bucket[u] = j
    bucket[-1] = m
    grid = 1 << 23
    by_x = {ix:k for k,ix in enumerate(sorted(set(active_x)))}
    lengths = np.empty((len(by_x),m),dtype=np.int16)
    begins = np.empty_like(lengths)
    numerators = np.empty_like(lengths,dtype=np.int64)
    for ix, pos in by_x.items():
        a,b = cuts[ix:ix+2]
        for j, (lo,hi) in enumerate(zip(breaks,breaks[1:])):
            if hi <= d:
                left, right = (d,lo), (d,hi)
            elif hi <= 2*d:
                require(lo >= d, "sector crosses a chart boundary")
                left, right = (2*d-lo,d), (2*d-hi,d)
            elif hi <= 3*d:
                require(lo >= 2*d, "sector crosses the vertical boundary")
                left, right = (lo-2*d,-d), (hi-2*d,-d)
            else:
                require(lo >= 3*d, "sector crosses a chart boundary")
                left, right = (d,lo-4*d), (d,hi-4*d)
            def image(X,t):
                ux,uy = t
                return -28*X*ux + 10*q*uy, 3*q*ux

            img_min = image(a,right)
            img_max = image(b,left)
            phase_lo = phase_of_angular_vector(*img_min,d)
            phase_hi = phase_of_angular_vector(*img_max,d)
            require(phase_lo <= phase_hi, "angular ordering failed")
            begin = bucket[phase_lo]
            finish = bucket[phase_hi]
            begins[pos,j] = begin % m
            lengths[pos,j] = min(m,finish-begin+1)
            def weight_bound(x, t):
                vx, vy = map(abs, image(x,t))
                ux, uy = map(abs, t)
                ynorm = 10*q*(25*ux+13*uy)
                return (grid*(25*vx+13*vy) + ynorm-1)//ynorm

            numerators[pos,j] = max(weight_bound(x,t) for x in (a,b) for t in (left,right))
    xidx = np.array([by_x[ix] for ix in active_x],dtype=np.int32)
    return grid, numerators[xidx], begins[xidx], lengths[xidx]


class TransitionMax:
    """Separable spatial maxima and exact cyclic range maxima on angular sectors."""

    def __init__(self, edges, starts, lengths):
        width = max(map(len,edges))
        self.neighbors = np.array([e+[e[0]]*(width-len(e)) for e in edges],dtype=np.int32).T.copy()
        m = starts.shape[1]
        levels = np.array([max(0,k.bit_length()-1) for k in range(m+1)],dtype=np.int8)[lengths]
        self.groups = []
        for k in range(int(levels.max())+1):
            rows, modes = np.nonzero(levels==k)
            if not len(rows):
                continue
            left = starts[rows,modes]
            right = (left + lengths[rows,modes] - (1<<k)) % m
            self.groups.append((k,rows.astype(np.int32),modes.astype(np.int16),left,right))

    def __call__(self, phi):
        values = phi[self.neighbors[0]]
        for neighbors in self.neighbors[1:]:
            np.maximum(values,phi[neighbors],out=values)
        result = np.empty_like(values)
        k = 0
        for level, rows, modes, left, right in self.groups:
            while k < level:
                values = np.maximum(values,np.roll(values,-(1<<k),axis=1))
                k += 1
            result[rows,modes] = np.maximum(values[rows,left],values[rows,right])
        return result


def propose_and_verify(numerators, denominator, transition, expansion, iterations):
    """Propose with floats, then verify all multiplicative inequalities in int64."""
    w = np.log(numerators/denominator)
    target = math.log(float(expansion))
    phi = np.zeros_like(w)
    for i in range(iterations+1):
        next_values = w + transition(phi)
        if i % 5 == 0 or i == iterations:
            residual = float(np.max(next_values-phi))
            print("iteration", i, "untrusted ceiling", residual, flush=True)
            if residual < target - 1e-12:
                break
        if i < iterations:
            phi = 0.5*(phi + next_values - target)
    limit = (1<<63)-1
    product = max(int(numerators.max())*expansion.denominator,denominator*expansion.numerator)
    allowed = limit // product
    require(allowed > 16, "no int64 margin")
    untrusted = np.exp(phi-float(phi.max())) * min(10**12,allowed//2)
    require(bool(np.all(np.isfinite(untrusted))), "nonfinite candidate")
    certificate = np.maximum(np.rint(untrusted).astype(np.int64),1)
    require(int(certificate.min()) > 0 and int(certificate.max()) <= allowed, "int64 bound failed")
    lhs = numerators * expansion.denominator * transition(certificate)
    rhs = denominator * expansion.numerator * certificate
    require(bool(np.all(lhs <= rhs)),"exact multiplicative potential inequality failed")


# Newhouse et al., equations (11) and (12). Destinations are one-based.
RETURN_TIMES = (2, 2, 2, 2, 5, 5, 6, 5, 2, 2, 6, 7, 6)
RETURN_DESTINATIONS = (
    (1, 2, 3, 4, 5, 6, 11, 12),
    (8, 13),
    (9,),
    (10,),
    (1, 2, 3, 3),
    (1, 2),
    (1, 1),
    (1, 1, 2, 2, 3, 3),
    (9, 10),
    (1, 2, 3, 4, 5, 6, 7, 8),
    (1, 1, 2, 2, 3, 3, 4, 4, 5, 5),
    (1, 1, 2, 2, 3, 3),
    (1, 1, 2, 2, 3, 3, 4, 4, 5, 5),
)


def tower_rows():
    starts = []
    size = 0
    for return_time in RETURN_TIMES:
        starts.append(size)
        size += return_time

    rows = []
    for start, return_time, destinations in zip(
        starts, RETURN_TIMES, RETURN_DESTINATIONS, strict=True
    ):
        rows.extend((start + level,) for level in range(1, return_time))
        rows.append(tuple(starts[destination - 1] for destination in destinations))
    require(len(rows) == size == 52, "invalid return tower size")
    return rows


def log_bounds(x, terms=24):
    require(x > 1, "invalid logarithm argument")
    y = (x - 1) / (x + 1)
    partial = 2 * sum(y ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = 2 * y ** (2 * terms + 1) / ((2 * terms + 1) * (1 - y * y))
    return partial, partial + tail


def verify_tower():
    rows = tower_rows()
    weights = [1] * len(rows)
    for _ in range(1024):
        weights = [sum(weights[j] for j in row) for row in rows]

    largest = max(weights)
    weights = [weight * 10**24 // largest for weight in weights]
    require(min(weights) > 0, "nonpositive tower weight")

    # Bound the spectral radius by rational component ratios, rounded outward.
    scale = 10**18
    products = [sum(weights[j] for j in row) for row in rows]
    scaled_lower = min(scale * val // weight for val, weight in zip(products, weights))
    scaled_upper = max(
        (scale * val + weight - 1) // weight for val, weight in zip(products, weights)
    )
    require(all(
        scaled_lower * weight <= scale * val <= scaled_upper * weight
        for val, weight in zip(products, weights)
    ), "invalid tower spectral ratio")

    tower_lower, _ = log_bounds(Fraction(scaled_lower, scale))
    _, tower_upper = log_bounds(Fraction(scaled_upper, scale))
    require(Fraction("0.46469") < Fraction(LOWER) < tower_lower, "invalid lower endpoint")
    require(tower_upper < Fraction("0.46469925638151"), "tower upper check failed")


def main():
    verify_tower()
    require(exact_log_upper_bound(EXPANSION) < UPPER, "rational entropy endpoint failed")
    bins, boxes, adj, comps = bounded_graph(12)
    q,cuts,boxes,adj,comps = refined_graph(bins,boxes,adj,comps,16)
    print("spatial SCC sizes", sorted(map(len,comps),reverse=True),flush=True)
    active_x, edges = active_components(q,cuts,boxes,adj,comps)
    den, nms, starts, lens = tangent_bounds(q,cuts,active_x,64)
    print("states",nms.shape,flush=True)
    op = TransitionMax(edges,starts,lens)
    propose_and_verify(nms,den,op,EXPANSION,100)
    print(json.dumps({"interval":[LOWER, str(UPPER)]}))


if __name__ == "__main__":
    main()
