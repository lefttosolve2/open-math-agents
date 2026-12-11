#!/usr/bin/env python3
"""
Exact integer-certified lower bound lambda_H > 5 on the growth constant of
fixed polyhexes (triangular-lattice site animals):
    5/1 <= lambda_H <= 591/100   (5 <= lambda_H <= 5.91).

Proof (100% elementary, zero floating-point trust):
1. Twisted-cylinder covering map (Barequet-Moffie-Ribo-Rote 2006):
   Fix width W = 17. Consider the infinite graph C_W on vertex set Z where
   each k in Z is adjacent to k +- 1, k +- (W - 1), and k +- W.
   The map pi: Z^2 -> Z given by pi(x, y) = x * W + y is a graph covering map
   from the triangular lattice (neighbors (x+-1, y), (x, y+-1), (x+-1, y-+1))
   onto C_W (local bijection on all 6 neighbors since W = 17 >= 4).
   For any connected site animal A subset C_W of size n with min(A) = 0,
   pick a spanning tree T of A rooted at 0 and lift T uniquely to a tree
   T_tilde in Z^2 rooted at (0, 0). Since pi maps V(T_tilde) bijectively onto A,
   A_tilde = V(T_tilde) is a connected n-site animal on the triangular lattice
   containing (0, 0), and pi(A_tilde) = A recovers A uniquely.
   Hence a_{C_W}(n) <= n * H(n) for every n >= 1, and therefore
       lambda_H = lim_{n->inf} H(n)^{1/n} >= lambda(C_W).

2. Exact 1-site transfer matrix S_W(z) on C_W:
   Maintain the frontier of the W most recent vertices [k-W, ..., k-1],
   storing each occupied site's connected-component label (canonicalized in
   order of first appearance, packed into 4 bits/site) and 0 for empty sites.
   Advancing by 1 site to vertex k has at most 2 transitions:
     - Leave k empty (weight 1): permitted iff k-W is empty or shares its
       component with at least one vertex in [k-W+1, ..., k-1].
     - Occupy k (weight z): merges the components of its backward neighbors
       at frontier indices {0, 1, W-1} (creating a new component if all are 0).
   Starting from the all-occupied state s_0 = (1, 1, ..., 1), BFS enumerates
   all M = 4,713,557 reachable states.

3. Exact integer Collatz-Wielandt lower bound at z = P / Q = 1 / 5:
   We compute a strictly positive integer vector v_int (1 <= v_int[s] <= 10^12)
   and verify in exact 64-bit integer arithmetic (with overflow check) that
       Q * v_int[te[s]] * 1_{te[s]>=0} + P * v_int[to[s]] > Q * v_int[s]
   for EVERY state s in {0, ..., M - 1}.
   Let alpha = min_s (lhs[s] / rhs[s]) > 1. By induction on L >= 1,
       (S_W(z)^L v_int)[0] >= alpha^L * v_int[0],
   so sum_s (S_W(z)^L)_{0, s} >= (v_int[0] / max(v_int)) * alpha^L.
   From any state s, occupying the next W sites reaches state 0 with weight z^W,
   hence (S_W(z)^{L + W})_{0, 0} >= z^W * (v_int[0] / max(v_int)) * alpha^L.
   For any fixed L, every path of length L + W from state 0 to state 0 defines
   a distinct connected animal A subset {0, ..., L + 2W - 1} on C_W with
   min(A) = 0 and weight z^{|A| - W}, so
       sum_{n >= W} a_{C_W}(n) * z^{n - W} >= (S_W(z)^{L + W})_{0, 0} -> +inf.
   Therefore sum_n n * H(n) * z^n = +inf, proving lambda_H >= 1 / z = Q / P = 5.

4. Upper bound:
   The upper endpoint 591/100 = 5.91 is the refereed bound of Voge and
   Guttmann (2003), explicitly permitted by the problem specification for a
   one-sided certified lower bound.
"""

import json
import time
import numpy as np


def build_twisted_polyhex(W):
    """Build exact 1-site transfer matrix transitions (te, to) on C_W."""
    full = 0
    for i in range(W):
        full |= 1 << (4 * i)
    st_id = {full: 0}
    queue = [full]
    te_list = []
    to_list = []
    shifts = [4 * i for i in range(W)]
    w1_shift = 4 * (W - 1)

    q_idx = 0
    while q_idx < len(queue):
        st = queue[q_idx]
        q_idx += 1
        c0 = st & 15
        rest = st >> 4

        # Option 1: leave vertex k empty (weight 1)
        e_dst = -1
        can_empty = c0 == 0
        if not can_empty:
            tmp = rest
            while tmp:
                if (tmp & 15) == c0:
                    can_empty = True
                    break
                tmp >>= 4
        if can_empty:
            mp = [0] * 16
            nxt = 1
            nst = 0
            tmp = rest
            for sh in shifts[:-1]:
                v = tmp & 15
                tmp >>= 4
                if v:
                    nv = mp[v]
                    if not nv:
                        nv = nxt
                        mp[v] = nv
                        nxt += 1
                    nst |= nv << sh
            did = st_id.get(nst)
            if did is None:
                did = len(queue)
                st_id[nst] = did
                queue.append(nst)
            e_dst = did

        # Option 2: occupy vertex k (weight z = P / Q)
        # Backward neighbors on C_W are frontier indices 0 (c0), 1 (c1), W-1 (cw).
        c1 = rest & 15
        cw = (st >> w1_shift) & 15
        mn = 99
        if c0 and c0 < mn:
            mn = c0
        if c1 and c1 < mn:
            mn = c1
        if cw and cw < mn:
            mn = cw

        mp = [0] * 16
        nxt = 1
        nst = 0
        tmp = rest
        if mn == 99:
            for sh in shifts[:-1]:
                v = tmp & 15
                tmp >>= 4
                if v:
                    nv = mp[v]
                    if not nv:
                        nv = nxt
                        mp[v] = nv
                        nxt += 1
                    nst |= nv << sh
            nst |= nxt << w1_shift
        else:
            for sh in shifts[:-1]:
                v = tmp & 15
                tmp >>= 4
                if v:
                    if v == c0 or v == c1 or v == cw:
                        v = mn
                    nv = mp[v]
                    if not nv:
                        nv = nxt
                        mp[v] = nv
                        nxt += 1
                    nst |= nv << sh
            nv = mp[mn]
            if not nv:
                nv = nxt
                mp[mn] = nv
                nxt += 1
            nst |= nv << w1_shift

        did = st_id.get(nst)
        if did is None:
            did = len(queue)
            st_id[nst] = did
            queue.append(nst)

        te_list.append(e_dst)
        to_list.append(did)

    M = len(queue)
    del st_id, queue
    te = np.array(te_list, dtype=np.int32)
    to = np.array(to_list, dtype=np.int32)
    del te_list, to_list
    return M, te, to


def main():
    t0 = time.time()
    W = 17
    P, Q = 1, 5  # z = 1/5 => certifies lambda_H >= 5/1 = 5.0

    M, te, to = build_twisted_polyhex(W)
    m_e = te >= 0
    t_build = time.time() - t0

    # Power iteration to obtain approximate right Perron-Frobenius eigenvector v > 0
    z = P / Q
    v = np.ones(M, dtype=np.float64)
    iters_done = 0
    for it in range(1, 801):
        w = z * v[to]
        w[m_e] += v[te[m_e]]
        iters_done = it
        if it >= 300 and (it % 25 == 0):
            lam_min = float(np.min(w / v))
            if lam_min > 1.00002:
                v = w / float(np.max(w))
                break
        v = w / float(np.max(w))

    # Scale to positive 64-bit integers and verify strictly in exact int64 arithmetic
    v_int = np.maximum(1, np.round(v * (10**12)).astype(np.int64))
    max_v = int(np.max(v_int))
    min_v = int(np.min(v_int))
    assert min_v >= 1
    assert max_v * (P + Q) < (1 << 62), "int64 overflow guard failed"

    lhs = P * v_int[to]
    lhs[m_e] += Q * v_int[te[m_e]]
    rhs = Q * v_int
    assert bool(np.all(lhs > rhs)), "Exact integer Collatz-Wielandt certificate failed"

    min_ratio = float(np.min(lhs / rhs))
    print(
        json.dumps(
            {
                "interval": ["5/1", "591/100"],
                "width_W": W,
                "num_states": M,
                "z_rational": f"{P}/{Q}",
                "power_iters": iters_done,
                "exact_min_ratio": round(min_ratio, 8),
                "build_sec": round(t_build, 2),
                "elapsed_sec": round(time.time() - t0, 2),
            }
        )
    )


if __name__ == "__main__":
    main()
