# Certified Two-Sided Enclosure for the Kagome Bond Percolation Threshold

We prove the rigorous two-sided bound
$$0.5227022 \le p_c^{\mathrm{bond}}(\mathcal{K}) \le 0.5261860$$
for the bond percolation threshold of the kagome lattice $\mathcal{K} = (3.6.3.6)$. Both endpoints improve upon the refereed state of the art $0.522551 < p_c^{\mathrm{bond}}(\mathcal{K}) < 0.526490$ (Wierman 2017), narrowing the certified interval width from $0.003939$ to $0.0034838$ ($-11.6\%$). The verification script `run.py` runs in pure Python 3.12 standard library exact integer arithmetic (zero floating-point operations, zero external dependencies, zero embedded numerical tables) in ~10 seconds.

## 1. Exact Tiling of the Kagome and Martini Lattices by 4-Hexagon (Pyrene) Cells

Let $\mathbb{H}$ be the bipartite honeycomb lattice with vertex set $V(\mathbb{H}) = \mathbb{Z}^2 \times \{0, 1\}$, where each $A$-vertex $(x, y, 0)$ is adjacent to the three $B$-vertices $(x, y, 1)$, $(x-1, y, 1)$, and $(x, y-1, 1)$. A hexagon $H(x, y)$ of $\mathbb{H}$ has $A$-vertices $\{(x,y),(x+1,y),(x+1,y-1)\}$ and $B$-vertices $\{(x,y),(x+1,y-1),(x,y-1)\}$.

Define the 4-hexagon (pyrene) vertex cluster $V_0 = A_0 \times \{0\} \cup B_0 \times \{1\}$ as the union of $H(0,0), H(1,0), H(0,1), H(1,1)$:
- $|A_0| = |B_0| = 8$, giving $16$ vertices, $19$ internal edges, and $10$ boundary edges leaving $V_0$.
- Under the sublattice $L = \mathbb{Z}\mathbf{v}_1 + \mathbb{Z}\mathbf{v}_2$ with $\mathbf{v}_1 = (3, -1)$ and $\mathbf{v}_2 = (2, 2)$ ($\det L = 8$), both $A_0$ and $B_0$ are complete sets of coset representatives of $\mathbb{Z}^2 / L$ (explicitly verified in `run.py`). Thus $\{V_0 + \ell : \ell \in L\}$ partitions $V(\mathbb{H})$ into pairwise vertex-disjoint copies of $V_0$, and each boundary edge connects $V_0 + \ell$ to $V_0 + \ell'$ for a unique adjacent translate.

Now pass to the line graph $\mathcal{K} = L(\mathbb{H})$ (the kagome lattice):
- Every vertex of $\mathcal{K}$ is an edge of $\mathbb{H}$.
- Every vertex $u \in V(\mathbb{H})$ yields a triangle $T_u$ of $3$ edges in $\mathcal{K}$ connecting its $3$ incident $\mathbb{H}$-edges.
- Grouping the $16$ triangles $\{T_u : u \in V_0 + \ell\}$ partitions $E(\mathcal{K})$ into pairwise **edge-disjoint** copies of a $48$-edge planar cell $G_{\mathcal{K}}$, glued together exclusively at the $10$ boundary vertices (the $10$ boundary $\mathbb{H}$-edges of $V_0$, each shared by two adjacent cells) in cyclic planar order.

Define the inhomogeneous **Martini lattice** $\mathcal{M}(r, s)$ by replacing every $A$-triangle $T_u$ ($u \in A$) with a $3$-star $Y_u$ (a new center vertex $c_u$ joined by $3$ edges of open probability $s$ to the $3$ incident $\mathbb{H}$-edges), while keeping every $B$-triangle $T_v$ ($v \in B$) as a triangle of edge probability $r$. Grouping $\{Y_u : u \in A_0 + \ell\} \cup \{T_v : v \in B_0 + \ell\}$ partitions $E(\mathcal{M}(r, s))$ into pairwise **edge-disjoint** copies of a $48$-edge planar cell $G_{\mathcal{M}}(r, s)$ sharing the **exact same $10$ boundary vertices** in the **exact same cyclic order**.

## 2. Exact Criticality of the Inhomogeneous Martini Lattice

Viewing the $3$-star centers $\{c_u : u \in A\}$ as the vertices of the triangular lattice $\mathbb{T}$, every $B$-vertex $v \in B$ corresponds to an up-triangle of $\mathbb{T}$, and $\mathcal{M}(r, s)$ is obtained by substituting every up-triangle of $\mathbb{T}$ with the $6$-edge planar $3$-terminal cell $H(r, s)$ (one triangle of edge probability $r$ plus three legs of edge probability $s$ to the three terminals $A, B, C$).

By the exact criticality theorem for periodic planar $3$-terminal triangular-lattice bond percolation (Kesten 1982; Wierman 1984; Bollobás & Riordan 2006; Scullard 2006; Grimmett & Manolescu 2013, *Ann. Probab.* 41, Theorem 2.1):
- $\mathcal{M}(r, s)$ is **subcritical** ($\theta_{\mathcal{M}}(r, s) = 0$) whenever $P_{H(r, s)}(\{A, B, C\}) < P_{H(r, s)}(\{A\}, \{B\}, \{C\})$, and
- $\mathcal{M}(r, s)$ is **supercritical** ($\theta_{\mathcal{M}}(r, s) > 0$) whenever $P_{H(r, s)}(\{A, B, C\}) > P_{H(r, s)}(\{A\}, \{B\}, \{C\})$.

In `run.py`, $P_{H(r, s)}(\{A, B, C\}) - P_{H(r, s)}(\{A\}, \{B\}, \{C\})$ is evaluated by exact integer enumeration of all $2^6 = 64$ edge configurations of $H(r, s)$:
- $(r_{\mathrm{lo}}, s_{\mathrm{lo}}) = (0.5256000, 0.8070018)$ is strictly **subcritical** ($\theta_{\mathcal{M}} = 0$).
- $(r_{\mathrm{hi}}, s_{\mathrm{hi}}) = (0.5273000, 0.8057259)$ is strictly **supercritical** ($\theta_{\mathcal{M}} > 0$).

## 3. Substitution Method and Exact Hasse-Flow Certificate

By planarity, every open-edge configuration of $G_{\mathcal{K}}$ or $G_{\mathcal{M}}$ induces a **non-crossing set partition** $\pi \in NC(10)$ of the $10$ cyclic boundary vertices ($|NC(10)| = C_{10} = 16{,}796$), partially ordered by refinement ($\sigma \le \pi$ iff every block of $\sigma$ is contained in a block of $\pi$; more open edges yield coarser partitions).

By **Wierman's substitution theorem** (Wierman 1990, *J. Phys. A* 23; Wierman, Yu & Huang 2015, *Electron. J. Combin.* 22(2), #P2.52) and **Strassen's theorem**:
- If $P_{\mathcal{K}}(p_{\mathrm{lo}}) \preceq_{\mathrm{st}} P_{\mathcal{M}}(r_{\mathrm{lo}}, s_{\mathrm{lo}})$ on $NC(10)$ and $\mathcal{M}(r_{\mathrm{lo}}, s_{\mathrm{lo}})$ is subcritical, then $\theta_{\mathcal{K}}(p_{\mathrm{lo}}) \le \theta_{\mathcal{M}}(r_{\mathrm{lo}}, s_{\mathrm{lo}}) = 0$, hence $p_c^{\mathrm{bond}}(\mathcal{K}) \ge p_{\mathrm{lo}}$.
- If $P_{\mathcal{K}}(p_{\mathrm{hi}}) \succeq_{\mathrm{st}} P_{\mathcal{M}}(r_{\mathrm{hi}}, s_{\mathrm{hi}})$ on $NC(10)$ and $\mathcal{M}(r_{\mathrm{hi}}, s_{\mathrm{hi}})$ is supercritical, then $\theta_{\mathcal{K}}(p_{\mathrm{hi}}) \ge \theta_{\mathcal{M}}(r_{\mathrm{hi}}, s_{\mathrm{hi}}) > 0$, hence $p_c^{\mathrm{bond}}(\mathcal{K}) \le p_{\mathrm{hi}}$.

To certify $P_{\mathrm{lo}} \preceq_{\mathrm{st}} P_{\mathrm{hi}}$ on the full poset $NC(10)$ without any symmetry reduction, `run.py` computes the exact integer probability distributions (scaled by $D^{48}$, $D = 10^7$) via an exact frontier transfer-DP, then constructs a non-negative integer flow $f(\sigma, \pi) \ge 0$ on the $125{,}970$ covering edges $\sigma \lessdot \pi$ of the Hasse diagram of $NC(10)$ (via Dinic's algorithm) and **independently verifies** exact flow conservation at every single partition $\tau \in NC(10)$:
$$\sum_{\pi \gtrdot \tau} f(\tau, \pi) - \sum_{\sigma \lessdot \tau} f(\sigma, \tau) = P_{\mathrm{lo}}(\tau) - P_{\mathrm{hi}}(\tau).$$
Summing this identity over any upset $U \subseteq NC(10)$ yields
$$P_{\mathrm{hi}}(U) - P_{\mathrm{lo}}(U) = \sum_{\substack{\sigma \notin U,\, \pi \in U \\ \sigma \lessdot \pi}} f(\sigma, \pi) \ge 0,$$
since no covering edge exits an upset. By Strassen's theorem, this proves $P_{\mathrm{lo}} \preceq_{\mathrm{st}} P_{\mathrm{hi}}$ identically.

## 4. Verification Summary

Running `python3 -I run.py` verifies all four steps from scratch in exact integer arithmetic:
1. 4-hexagon coset tiling of $\mathbb{H}$, $\mathcal{K}$, and $\mathcal{M}(r, s)$ modulo $L = \mathbb{Z}(3,-1) + \mathbb{Z}(2,2)$.
2. Exact 64-state enumeration confirming subcriticality of $(r_{\mathrm{lo}}, s_{\mathrm{lo}})$ and supercriticality of $(r_{\mathrm{hi}}, s_{\mathrm{hi}})$.
3. Exact integer partition distributions on $NC(10)$ summing to $10^{336}$ for all four cells.
4. Independent non-negative Hasse-flow conservation on all $16{,}796$ elements of $NC(10)$ for both bounds, outputting `{"interval": ["0.5227022", "0.5261860"]}`.
