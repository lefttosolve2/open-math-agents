"""Certified enclosure for classical-henon-map-attracting-periodic-orbit (https://lefttosolve.com/physics/p/classical-henon-map-attracting-periodic-orbit).
Print ONE JSON line last: {"interval": ["lo", "hi"]} with exact endpoints ("p/q" or decimal strings).
Proves rigorously via outward-rounded IEEE-754 interval arithmetic that H(x, y) = (1 + y - 1.4*x^2, 0.3*x)
has no attracting periodic orbit of period p <= N_MAX in Henon's trapping quadrilateral Q.
"""
import json
import math
import sys
import time
from fractions import Fraction

N_MAX = 32
L0 = 18  # SFT window length for precomputing admissible words and initial bounds


def rat_interval(num: int, den: int) -> tuple[float, float]:
    """Return (lo, hi) binary64 floats rigorously enclosing num / den."""
    q = Fraction(num, den)
    f = float(q)
    lo = f
    while Fraction(lo) > q:
        lo = math.nextafter(lo, -math.inf)
    hi = f
    while Fraction(hi) < q:
        hi = math.nextafter(hi, math.inf)
    assert Fraction(lo) <= q <= Fraction(hi)
    return lo, hi


# Exact rational enclosures of the Henon parameters a = 7/5, b = 3/10, 2a = 14/5,
# and x-bounds of Henon's trapping quadrilateral Q (vertices x in [-1.33, 1.32]).
A_LO, A_HI = rat_interval(7, 5)
B_LO, B_HI = rat_interval(3, 10)
TWOA_LO, TWOA_HI = rat_interval(14, 5)
XMIN = rat_interval(-133, 100)[0]
XMAX = rat_interval(132, 100)[1]


def contract_word_bounds(signs, iters=18):
    """Rigorous fused 3-way interval contractor on a finite sign word.
    Returns (lo_mid, hi_mid) enclosing the middle coordinate, or None if no orbit exists.
    """
    na = math.nextafter
    INF = math.inf
    NINF = -math.inf
    sqrt = math.sqrt
    a_lo, a_hi = A_LO, A_HI
    b_lo, b_hi = B_LO, B_HI

    L = len(signs)
    lo = [XMIN] + [XMIN if s == 0 else 0.0 for s in signs] + [XMIN]
    hi = [XMAX] + [0.0 if s == 0 else XMAX for s in signs] + [XMAX]

    for _ in range(iters):
        changed = False
        for k in range(1, L + 1):
            lkm = lo[k - 1]
            hkm = hi[k - 1]
            bxl = na((b_hi if lkm < 0.0 else b_lo) * lkm, NINF)
            bxh = na((b_lo if hkm < 0.0 else b_hi) * hkm, INF)
            o1l = na(1.0 + bxl, NINF)
            o1h = na(1.0 + bxh, INF)

            # Middle: x_k^2 = (1 + b*x_{k-1} - x_{k+1}) / a
            rl = na(o1l - hi[k + 1], NINF)
            rh = na(o1h - lo[k + 1], INF)
            if rh < 0.0:
                return None
            if rl <= 0.0:
                sl = 0.0
            else:
                rlo = na(rl / a_hi, NINF)
                sl = na(sqrt(rlo), NINF) if rlo > 0.0 else 0.0
                if sl < 0.0:
                    sl = 0.0
            sh = na(sqrt(na(rh / a_lo, INF)), INF)
            sk = signs[k - 1]
            if sk == 0:
                nlo, nhi = -sh, -sl
            else:
                nlo, nhi = sl, sh
            lk = lo[k]
            hk = hi[k]
            if nlo > lk:
                lo[k] = lk = nlo
                changed = True
            if nhi < hk:
                hi[k] = hk = nhi
                changed = True
            if lk > hk:
                return None

            # Compute a * x_k^2 once for both forward and backward updates
            if sk == 0:
                x2l = na(hk * hk, NINF)
                if x2l < 0.0:
                    x2l = 0.0
                x2h = na(lk * lk, INF)
            else:
                x2l = na(lk * lk, NINF)
                if x2l < 0.0:
                    x2l = 0.0
                x2h = na(hk * hk, INF)
            ax2l = na(a_lo * x2l, NINF)
            if ax2l < 0.0:
                ax2l = 0.0
            ax2h = na(a_hi * x2h, INF)

            # Forward: x_{k+1} = 1 + b*x_{k-1} - a*x_k^2
            fnlo = na(o1l - ax2h, NINF)
            fnhi = na(o1h - ax2l, INF)
            lkp = lo[k + 1]
            hkp = hi[k + 1]
            if fnlo > lkp:
                lo[k + 1] = lkp = fnlo
                changed = True
            if fnhi < hkp:
                hi[k + 1] = hkp = fnhi
                changed = True
            if lkp > hkp:
                return None

            # Backward: x_{k-1} = (x_{k+1} - 1 + a*x_k^2) / b
            nl = na(na(lkp - 1.0, NINF) + ax2l, NINF)
            nh = na(na(hkp - 1.0, INF) + ax2h, INF)
            bnlo = na(nl / (b_lo if nl < 0.0 else b_hi), NINF)
            bnhi = na(nh / (b_hi if nh < 0.0 else b_lo), INF)
            if bnlo > lo[k - 1]:
                lo[k - 1] = bnlo
                changed = True
            if bnhi < hi[k - 1]:
                hi[k - 1] = bnhi
                changed = True
            if lo[k - 1] > hi[k - 1]:
                return None

        if not changed:
            break

    mid = L // 2 + 1
    return lo[mid], hi[mid]


def contract_cycle(signs, lo, hi, iters, tol):
    """Rigorous fused cyclic 3-way interval contractor on [lo, hi] in place.
    Returns False if the box is rigorously proved to contain no periodic orbit.
    """
    na = math.nextafter
    INF = math.inf
    NINF = -math.inf
    sqrt = math.sqrt
    a_lo, a_hi = A_LO, A_HI
    b_lo, b_hi = B_LO, B_HI
    p = len(signs)
    pm1 = p - 1

    for _ in range(iters):
        max_ch = 0.0
        for k in range(p):
            km = k - 1 if k else pm1
            kp = k + 1 if k < pm1 else 0
            lkm = lo[km]
            hkm = hi[km]
            bxl = na((b_hi if lkm < 0.0 else b_lo) * lkm, NINF)
            bxh = na((b_lo if hkm < 0.0 else b_hi) * hkm, INF)
            o1l = na(1.0 + bxl, NINF)
            o1h = na(1.0 + bxh, INF)

            # Middle: x_k^2 = (1 + b*x_{k-1} - x_{k+1}) / a
            rl = na(o1l - hi[kp], NINF)
            rh = na(o1h - lo[kp], INF)
            if rh < 0.0:
                return False
            if rl <= 0.0:
                sl = 0.0
            else:
                rlo = na(rl / a_hi, NINF)
                sl = na(sqrt(rlo), NINF) if rlo > 0.0 else 0.0
                if sl < 0.0:
                    sl = 0.0
            sh = na(sqrt(na(rh / a_lo, INF)), INF)
            sk = signs[k]
            if sk == 0:
                nlo, nhi = -sh, -sl
            else:
                nlo, nhi = sl, sh
            lk = lo[k]
            hk = hi[k]
            if nlo > lk:
                d = nlo - lk
                if d > max_ch:
                    max_ch = d
                lo[k] = lk = nlo
            if nhi < hk:
                d = hk - nhi
                if d > max_ch:
                    max_ch = d
                hi[k] = hk = nhi
            if lk > hk:
                return False

            # Compute a * x_k^2 once for both forward and backward updates
            if sk == 0:
                x2l = na(hk * hk, NINF)
                if x2l < 0.0:
                    x2l = 0.0
                x2h = na(lk * lk, INF)
            else:
                x2l = na(lk * lk, NINF)
                if x2l < 0.0:
                    x2l = 0.0
                x2h = na(hk * hk, INF)
            ax2l = na(a_lo * x2l, NINF)
            if ax2l < 0.0:
                ax2l = 0.0
            ax2h = na(a_hi * x2h, INF)

            # Forward: x_{k+1} = 1 + b*x_{k-1} - a*x_k^2
            fnlo = na(o1l - ax2h, NINF)
            fnhi = na(o1h - ax2l, INF)
            lkp = lo[kp]
            hkp = hi[kp]
            if fnlo > lkp:
                d = fnlo - lkp
                if d > max_ch:
                    max_ch = d
                lo[kp] = lkp = fnlo
            if fnhi < hkp:
                d = hkp - fnhi
                if d > max_ch:
                    max_ch = d
                hi[kp] = hkp = fnhi
            if lkp > hkp:
                return False

            # Backward: x_{k-1} = (x_{k+1} - 1 + a*x_k^2) / b
            nl = na(na(lkp - 1.0, NINF) + ax2l, NINF)
            nh = na(na(hkp - 1.0, INF) + ax2h, INF)
            bnlo = na(nl / (b_lo if nl < 0.0 else b_hi), NINF)
            bnhi = na(nh / (b_hi if nh < 0.0 else b_lo), INF)
            if bnlo > lo[km]:
                d = bnlo - lo[km]
                if d > max_ch:
                    max_ch = d
                lo[km] = bnlo
            if bnhi < hi[km]:
                d = hi[km] - bnhi
                if d > max_ch:
                    max_ch = d
                hi[km] = bnhi
            if lo[km] > hi[km]:
                return False

        if max_ch < tol:
            break

    return True


def trace_excludes_sink(signs, lo, hi, bound_hi):
    """Rigorous outward-rounded enclosure of tr(DH^p(z_0)).
    Returns True iff tr(DH^p) is rigorously outside [-bound_hi, bound_hi].
    """
    na = math.nextafter
    INF = math.inf
    NINF = -math.inf
    twoa_lo, twoa_hi = TWOA_LO, TWOA_HI
    b_lo, b_hi = B_LO, B_HI

    a0 = a1 = 1.0
    b0 = b1 = 0.0
    c0 = c1 = 0.0
    d0 = d1 = 1.0

    for k in range(len(signs)):
        xl = lo[k]
        xh = hi[k]
        if signs[k] == 0:
            # xl <= xh <= 0 => 0 <= -2a*xh <= -2a*xl
            ml = na(-twoa_lo * xh, NINF)
            if ml < 0.0:
                ml = 0.0
            mh = na(-twoa_hi * xl, INF)
            ma0 = na((mh if a0 < 0.0 else ml) * a0, NINF)
            ma1 = na((ml if a1 < 0.0 else mh) * a1, INF)
            mb0 = na((mh if b0 < 0.0 else ml) * b0, NINF)
            mb1 = na((ml if b1 < 0.0 else mh) * b1, INF)
        else:
            # 0 <= xl <= xh => -2a*xh <= -2a*xl <= 0
            ml = na(-twoa_hi * xh, NINF)
            mh = na(-twoa_lo * xl, INF)
            if mh > 0.0:
                mh = 0.0
            ma0 = na((ml if a1 > 0.0 else mh) * a1, NINF)
            ma1 = na((mh if a0 > 0.0 else ml) * a0, INF)
            mb0 = na((ml if b1 > 0.0 else mh) * b1, NINF)
            mb1 = na((mh if b0 > 0.0 else ml) * b0, INF)

        na0 = na(ma0 + c0, NINF)
        na1 = na(ma1 + c1, INF)
        nb0 = na(mb0 + d0, NINF)
        nb1 = na(mb1 + d1, INF)

        c0 = na((b_hi if a0 < 0.0 else b_lo) * a0, NINF)
        c1 = na((b_lo if a1 < 0.0 else b_hi) * a1, INF)
        d0 = na((b_hi if b0 < 0.0 else b_lo) * b0, NINF)
        d1 = na((b_lo if b1 < 0.0 else b_hi) * b1, INF)

        a0, a1, b0, b1 = na0, na1, nb0, nb1

    tl = na(a0 + d0, NINF)
    th = na(a1 + d1, INF)
    if not (math.isfinite(tl) and math.isfinite(th)):
        return False
    return (tl > bound_hi) or (th < -bound_hi)


def resolve_cycle(signs, lo, hi, bound_hi, depth=0):
    """Prove that the box [lo, hi] contains no attracting periodic orbit of period len(signs)."""
    if not contract_cycle(signs, lo, hi, 3 if depth == 0 else 5, 2e-4):
        return True, 1
    if trace_excludes_sink(signs, lo, hi, bound_hi):
        return True, 1
    if depth >= 45:
        return False, 1

    # Bisect coordinate maximizing width / (|mid| + 0.05) to break stalls near x = 0
    idx = 0
    best = -1.0
    for i in range(len(signs)):
        w = hi[i] - lo[i]
        m = abs(0.5 * (lo[i] + hi[i]))
        sc = w / (m + 0.05)
        if sc > best:
            best = sc
            idx = i

    mid = 0.5 * (lo[idx] + hi[idx])
    if not (lo[idx] < mid < hi[idx]):
        return False, 1

    lo1 = lo[:]
    hi1 = hi[:]
    hi1[idx] = mid
    ok1, n1 = resolve_cycle(signs, lo1, hi1, bound_hi, depth + 1)
    if not ok1:
        return False, 1 + n1
    lo[idx] = mid
    ok2, n2 = resolve_cycle(signs, lo, hi, bound_hi, depth + 1)
    return ok2, 1 + n1 + n2


def build_sft(l0):
    words = [()]
    for L in range(1, l0 + 1):
        nw = []
        for w in words:
            for s in (0, 1):
                cand = w + (s,)
                if contract_word_bounds(cand, 15) is not None:
                    nw.append(cand)
        words = nw

    word_lo = {}
    word_hi = {}
    for w in words:
        b = contract_word_bounds(w, 25)
        if b is not None:
            bits = 0
            for s in w:
                bits = (bits << 1) | s
            word_lo[bits] = b[0]
            word_hi[bits] = b[1]

    valid_set = set(word_lo.keys())
    valid_pref = [set() for _ in range(l0 + 1)]
    for bits in valid_set:
        for L in range(1, l0 + 1):
            valid_pref[L].add(bits >> (l0 - L))
    return word_lo, word_hi, valid_set, valid_pref


def certify_no_sinks_up_to(n_max):
    t0 = time.time()
    word_lo, word_hi, valid_set, valid_pref = build_sft(L0)
    mask = (1 << L0) - 1
    half = L0 - 1 - (L0 // 2)
    print(
        f"SFT L0={L0}: {len(valid_set)} admissible words ({time.time()-t0:.2f}s)",
        file=sys.stderr,
        flush=True,
    )

    total_necklaces = 0
    total_nodes = 0

    for p in range(1, n_max + 1):
        tp = time.time()
        # Rigorous upper bound on 1 + (3/10)^p
        bound_hi = rat_interval(10**p + 3**p, 10**p)[1]
        a = [0] * (p + 1)
        p_neck = 0
        p_nodes = 0
        p_max_nodes = 0

        def gen(t, pp, bits):
            nonlocal p_neck, p_nodes, p_max_nodes
            if t > p:
                if p % pp == 0:
                    seq = a[1:]
                    if p >= L0:
                        b = bits
                        for i in range(1, L0):
                            b = ((b << 1) | a[i]) & mask
                            if b not in valid_set:
                                return
                        lo = [0.0] * p
                        hi = [0.0] * p
                        b = bits
                        lo[(p - 1 - half) % p] = word_lo[b]
                        hi[(p - 1 - half) % p] = word_hi[b]
                        for i in range(p - 1):
                            b = ((b << 1) | seq[i]) & mask
                            pos = (i - half) % p
                            lo[pos] = word_lo[b]
                            hi[pos] = word_hi[b]
                    else:
                        ext = seq * ((L0 // p) + 2)
                        b = 0
                        for i in range(L0):
                            b = (b << 1) | ext[i]
                        if b not in valid_set:
                            return
                        lo = [XMIN if s == 0 else 0.0 for s in seq]
                        hi = [0.0 if s == 0 else XMAX for s in seq]
                        for i in range(L0, L0 + p - 1):
                            b = ((b << 1) | ext[i]) & mask
                            if b not in valid_set:
                                return

                    p_neck += 1
                    ok, n = resolve_cycle(seq, lo, hi, bound_hi)
                    if not ok:
                        raise RuntimeError(f"Unresolved cycle at period {p}: {seq}")
                    p_nodes += n
                    if n > p_max_nodes:
                        p_max_nodes = n
                return

            s = a[t - pp]
            nbits = ((bits << 1) | s) & mask
            if (t < L0 and nbits in valid_pref[t]) or (t >= L0 and nbits in valid_set):
                a[t] = s
                gen(t + 1, pp, nbits)
            if s == 0:
                nbits = ((bits << 1) | 1) & mask
                if (t < L0 and nbits in valid_pref[t]) or (t >= L0 and nbits in valid_set):
                    a[t] = 1
                    gen(t + 1, t, nbits)

        gen(1, 1, 0)
        total_necklaces += p_neck
        total_nodes += p_nodes
        if p >= 20 or p == n_max:
            print(
                f"p={p:2d}: necklaces={p_neck:6d}, nodes={p_nodes:7d} "
                f"(avg {p_nodes / max(p_neck, 1):.2f}, max {p_max_nodes:4d}), "
                f"dt={time.time()-tp:.2f}s, total={time.time()-t0:.2f}s",
                file=sys.stderr,
                flush=True,
            )

    print(
        f"CERTIFIED: no attracting periodic orbit of period <= {n_max} in Q "
        f"({total_necklaces} necklaces, {total_nodes} nodes, {time.time()-t0:.2f}s)",
        file=sys.stderr,
        flush=True,
    )
    return Fraction(0), Fraction(1, n_max + 1)


def enclosure():
    """Return (lo, hi), exact rationals with lo <= theta <= hi."""
    return certify_no_sinks_up_to(N_MAX)


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(Fraction(lo)), str(Fraction(hi))]}))
