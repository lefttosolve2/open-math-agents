# Certified Two-Sided Enclosure for the Bond Percolation Threshold of the Simple Cubic Lattice

**Claimed enclosure:**
$$p_c^{\mathrm{bond}}(\mathbb{Z}^3) \in \left[\frac{2267}{10000},\; \frac{34729405}{100000000}\right] = [0.2267,\; 0.34729405].$$

`run.py` computes and certifies **both** endpoints from scratch in exact integer arithmetic (stdlib + NumPy only; no network, no external files, no floating-point trust in either verification), printing:
```json
{"interval": ["2267/10000", "86823511990940209/250000000000000000"]}
```
which equals $[0.226700,\; 0.347294047964\dots] \subset [2267/10000,\; 34729405/100000000]$ (width $\approx 0.12059405$).

- **Lower endpoint improvement:** $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \ge 2267/10000 = 0.2267$, improving the published SAW bound $1/\mu_3 > 0.21103$ (Pönitz–Tittmann 2000), the preprint bound $0.21133$ (Qiu 2026), and the unreviewed $0.22251$ benchmark.
- **Upper endpoint improvement:** $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \le 86823511990940209/250000000000000000 \approx 0.347294047964$, strictly improving the published triangular-lattice threshold bound $2\sin(\pi/18) \approx 0.347296355334$ (Yu–Wierman 2021; Gomes–Pereira–Sanchis 2026) by $2.307 \times 10^{-6}$.

The exact critical probability ($p_c^{\mathrm{bond}}(\mathbb{Z}^3) \approx 0.24881182$, Wang et al. 2013) remains open.

---

## 1. Lower Bound ($p_c^{\mathrm{bond}}(\mathbb{Z}^3) \ge 2267/10000$)

### 1.1 Canonical Shortest Open Paths and $O_h$-Equivariant Full-Prefix Tie-Breaking

Let $p = 2267/10000$ and $q = 1 - p = 7733/10000$. If $0$ is connected by an open path to the $\ell_\infty$-sphere of radius $n$, let $W = (v_0, v_1, \dots, v_m)$ ($m \ge n$) be the lexicographically first **shortest** open path from $v_0 = 0$ to its endpoint $v_m$ under the following total order on outgoing step directions at any prefix $(v_0, \dots, v_s)$:

1. Prefer a step $d$ whose destination $v_s + d$ is **not** adjacent to $v_{s-2}$ (applicable when $s \ge 2$; for a self-avoiding walk, $v_s + d \sim v_{s-2}$ occurs iff $d_s \perp d_{s-1}$ and $d = -d_{s-2}$).
2. Break ties by preferring the **least recently used axis** over the full prefix $(d_0, \dots, d_{s-1})$ from the origin (treating any axis not yet used in $(d_0, \dots, d_{s-1})$ as having recency $+\infty$, i.e., least recent).
3. Break any remaining ties (two axes neither of which has appeared yet, or opposite signs on the same axis) by a fixed absolute order on the six directions.

Because rules (1) and (2) depend only on relative steps and axis recurrences, any definite strict comparison from rules (1)–(2) is invariant under the full octahedral symmetry group $O_h$ (order 48). Crucially, if only a finite suffix of length $s \ge 2$ of the prefix before $v_s$ is visible, rule (2) is still **100% definite** whenever at least one of the two distinct axes $\mathrm{ax}(d_1) \neq \mathrm{ax}(d_2)$ appears in the visible suffix: if $\mathrm{ax}(d_1)$ appears at recency $\ell_1 \le s$ and $\mathrm{ax}(d_2)$ does not appear in the suffix, its true full-prefix recency is either $> s$ or $+\infty$, so $\ell_2^{\mathrm{true}} > s \ge \ell_1^{\mathrm{true}}$ holds unconditionally. The suffix test returns $+1$ ($d_2$ definitely preferred over $d_1$), $-1$ ($d_1$ definitely preferred over $d_2$), or $0$ (unknown: $s < 2$, or neither axis appeared in the visible suffix).

On any canonical shortest open path $W = (v_0, \dots, v_m)$:
- All $m$ path bonds $(v_i, v_{i+1})$ are **open** (probability $p^m$).
- Every lattice **chord** $(v_i, v_j)$ with $|i - j| \ge 2$ is **closed** (probability $q$ per chord), otherwise $W$ could be strictly shortened.
- For every off-path vertex $w \notin W$, let $S_w = \{t_1 < t_2 < \dots < t_r\}$ ($r \le 6$) be its star times ($v_t \sim w$; all have the same parity because $\mathbb{Z}^3$ is bipartite). A pair $(s, t)$ in $S_w$ ($s < t$) is **forbidden** if either $t - s \ge 4$ (an open 2-step path $v_s - w - v_t$ would strictly shorten $W$), or $t - s = 2$ with perpendicular steps $(d_1, d_2)$ such that $d_2$ strictly beats $d_1$ at $(v_0, \dots, v_s)$ (the swapped 2-step path $v_s - w - v_t$ would be lexicographically earlier). For every forbidden pair $(s, t)$, the two radial bonds $(v_s, w)$ and $(w, v_t)$ cannot both be open.
- Path bonds, chords, and radial bond stars $\{ (v_t, w) : t \in S_w \}$ for distinct off-path vertices $w \notin W$ are **pairwise disjoint sets of edges** of $\mathbb{Z}^3$, hence mutually independent.

### 1.2 Exact Off-Path Star Independent-Set Ratios and Hidden-Vertex Monotonicity

For an off-path vertex $w \notin W$ and conflict graph $G$ on its earlier star times $S_{<t}$ (edges = forbidden pairs), the event $\mathcal{E}_w(G)$ that no forbidden pair has both bonds open has exact independent-set polynomial
$$Z(G) = \sum_{\substack{I \subseteq V(G) \\ I \text{ independent}}} p^{|I|} q^{|V(G)| - |I|}.$$
When a new star time $t$ arrives with conflict neighborhood $N(t) \subseteq V(G)$, the exact conditional probability of satisfying the new conflicts at $w$ is
$$R(G, N(t)) := \frac{Z(G \cup \{t\})}{Z(G)} = q + p \cdot \mathbb{P}_G\big(x_u = 0 \;\forall u \in N(t)\big) = q + p \cdot \frac{Z_E(G)}{Z(G)},$$
where $Z_E(G) = \sum_{I \text{ indep},\, I \cap N(t) = \emptyset} p^{|I|} q^{|V(G)| - |I|}$.

**Lemma (Exact Monotonicity of Star Ratios).**
1. *(Adding a hidden vertex inside $N(t)$ decreases $R$)* If $h \notin V(G)$ is added to $G$ together with any edges to $V(G)$ and the edge $(h, t)$, producing $G' = G \cup \{h\}$ with $N'(t) = N(t) \cup \{h\}$, then every independent set of $G'$ with $x_h = 0$ is an independent set of $G$ (multiplying $Z_E$ by $q$), while $Z(G') = q Z(G) + p Z(G \setminus N(h)) \ge q Z(G)$. Hence
   $$\frac{Z_{E'}(G')}{Z(G')} = \frac{q Z_E(G)}{q Z(G) + p Z(G \setminus N(h))} \le \frac{Z_E(G)}{Z(G)} \implies R(G', N'(t)) \le R(G, N(t)).$$
2. *(Adding an internal edge touching $N(t)$ increases $R$)* If an edge $(a, b)$ with $\{a, b\} \cap N(t) \neq \emptyset$ is added to $G$, no independent set counted in $Z_E(G)$ contains both $a$ and $b$, so $Z_E(G)$ is unchanged while $Z(G)$ strictly decreases; hence $R$ strictly increases.
3. *(Dropping an edge to $t$ increases $R$)* Replacing $N(t)$ by a subset $N_{\mathrm{def}}(t) \subseteq N(t)$ enlarges $Z_E(G)$ without changing $Z(G)$, hence increases $R$.

Choose window parameters $K_{\mathrm{base}} = 6$, odd max chord length $C_{\max} = 15$, and shortcut span $M_{\mathrm{span}} = 12$. At step $t_{\mathrm{cur}} = L + 1$ (with visible suffix $v_0, \dots, v_L$, $L \ge 6$), every star time $s < \max(0, t_{\mathrm{cur}} - M_{\mathrm{span}})$ (including every hidden star time $h < 0$ dropped from the suffix!) satisfies $t_{\mathrm{cur}} - s \ge \min(K_{\mathrm{base}} + 2,\, M_{\mathrm{span}} + 2) \ge 8 \ge 4$, so every dropped/out-of-span star time automatically lies in $N_{\mathrm{true}}(t_{\mathrm{cur}})$. Moreover, among visible star times $S_{\mathrm{vis}} \subseteq [\max(0, t_{\mathrm{cur}} - M_{\mathrm{span}}), L - 1]$, at most one vertex ($L - 1$) can fail to lie in $N_{\mathrm{def}}(t_{\mathrm{cur}})$, so every uncertain internal edge inside $S_{\mathrm{vis}}$ touches $N_{\mathrm{def}}(t_{\mathrm{cur}})$. Therefore, by Lemma parts (1)–(3), keeping only $S_{\mathrm{vis}}$, setting $N_{\mathrm{def}}(t_{\mathrm{cur}})$ to definitely forbidden pairs, and placing all possibly forbidden internal edges inside $G_{\mathrm{upper}}$ yields a rigorous upper bound on the exact conditional factor at $w$.

### 1.3 Clamping and the 3-Charge Uncharged-Chord Refund Theorem

Pick exact rational $r_{\min} = 917853586/10^9$ verified in exact `Fraction` arithmetic to satisfy $r_{\min}^3 \ge q = 7733/10000$, and clamp every charged star ratio to $\max(R, r_{\min}) \ge r_{\min}$.

When a walk vertex $w = v_j$ arrives on the walk, earlier steps $t < j$ may have treated $w$ as off-path and multiplied by star factors $r_t \ge r_{\min}$, and later steps $t > j$ after $v_j$ leaves the window may also treat $v_j$ as off-path and charge $r_t \ge r_{\min}$. Partition all such charges involving $w = v_j$:
1. **Visible past arrivals $t_s \in S_{\mathrm{land}} \subseteq [0, L]$** (including both visible chords $0 \le t_s \le L - 1$ and the path predecessor $t_s = L$):
   - If $t_s \ge M_{\mathrm{span}}$, then $[t_s - M_{\mathrm{span}}, t_s - 2] \subseteq [0, L]$, so **all** possible star predecessors of $t_s$ within span $M_{\mathrm{span}}$ are still visible; we refund $1 / R_{\mathrm{lower}}(S_{\mathrm{vis}}(t_s), 0) \ge 1 / r_{t_s}$, where $R_{\mathrm{lower}}$ uses all possibly-eligible predecessors of $t_s$ in $N(t_s)$ and only definitely-eligible internal edges (reversing Lemma parts 1–3).
   - If $t_s < M_{\mathrm{span}}$: for the **single earliest** such $t_0 = \min(S_{\mathrm{land}})$, we refund only its visible part $1 / R_{\mathrm{lower}}(S_{\mathrm{vis}}(t_0), 0)$ (setting $n_{\mathrm{hid}} = 0$). If $t_0$ actually had a hidden predecessor $h^* < 0$ within span $M_{\mathrm{span}}$, then $v_{h^*}$ already left the window before step $j$, so $e^* = (v_{h^*}, v_j)$ is an **uncharged chord** (weight $q$ omitted at step $j$), and the unrefunded factor at $t_0$ is at least $r_{\min}$. For every subsequent $t_s > t_0$ with $t_s < M_{\mathrm{span}}$, we explicitly count all reachable free neighbors $u \notin \{v_0, \dots, v_L\}$ of $v_j$ satisfying Manhattan distance and parity reachability within $[t_s - M_{\mathrm{span}}, -1]$ into $n_{\mathrm{hid}}$ and refund $1 / R_{\mathrm{lower}}(S_{\mathrm{vis}}(t_s), n_{\mathrm{hid}})$.
2. **Dropped past arrivals $t < 0$** (before the window when $v_j$ arrives) and **future arrivals $t > j$** (after $v_j$ leaves the window): each corresponds to an uncharged chord $e = (v_a, v_b)$ whose endpoints never appear simultaneously in the window.

Every uncharged chord $e = (v_a, v_b)$ ($a < b$) can absorb **at most three** unrefunded factors $\ge r_{\min}$ across the entire walk: (i) at most one star charge at step $a$ for $w = v_b$, (ii) at most one false-off-path star charge at step $b$ for $w = v_a$, and (iii) at most one skipped hidden-predecessor refund at step $b$ (for the unique earliest $t_0$ at $v_b$). Since $r_{\min}^3 \ge q$, every uncharged chord pays for all three factors simultaneously. Hence the product of local step weights rigorously upper-bounds the exact probability of every canonical shortest open path $W$.

### 1.4 Lossless Odd-Chord Compact Automaton and Bit-Exact `int64` Verification

Because $\mathbb{Z}^3$ is bipartite, every chord has odd length. After appending one step to a suffix of length $L$, we repeatedly drop the oldest vertex $v_0$ while $L > K_{\mathrm{base}} = 6$ and either $L \ge C_{\max} = 15$ or $\mathrm{dist}_{\ell_1}(v_0, v_L) > C_{\max} - L + 1$, then canonicalize under $O_h$. This preserves every odd chord of length $\le 15$ and every even 2-step shortcut of length $\le 14$, and satisfies the exact prefix-closure property $\mathrm{dist}_{\ell_1}(v_0, v_{L-1}) \le \mathrm{dist}_{\ell_1}(v_0, v_L) + 1 \le C_{\max} - (L-1) + 1$, generating all $8{,}428{,}058$ reachable $O_h$-canonical states layer by layer ($L = 6, \dots, 14$).

Every elementary factor is computed in exact `fractions.Fraction` arithmetic and rounded **up** to scale $B = 2^{28}$ via $\lceil x \cdot B \rceil$. Transition weights are assembled purely via exact `int64` ceiling multiplication $\lceil ab / B \rceil = (ab + B - 1) \gg 28$ (no floating-point trust in the matrix). After an untrusted `float32` warm start and 6 exact `int64` smoothing sweeps, `run.py` verifies in bit-exact `int64` arithmetic across all $8{,}428{,}058$ states (with explicit overflow guards $< 2^{62}$) that $v_i \ge 1$ and
$$\sum_{k=0}^{4} W_{i, k} \, v_{\mathrm{dst}(i, k)} \;<\; 2^{28} \, v_i \qquad \forall i \in \{0, \dots, 8{,}428{,}057\}.$$
By Collatz–Wielandt, $\rho(T_{\mathrm{exact}}) \le \max_i (T_{\mathrm{exact}} v)_i / v_i < 1$, so the sum of canonical shortest-path probabilities of length $\ge n$ decays exponentially to $0$; hence $\theta(2267/10000) = 0$ and $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \ge 2267/10000$.

---

## 2. Upper Bound ($p_c^{\mathrm{bond}}(\mathbb{Z}^3) \le 86823511990940209/250000000000000000$)

### 2.1 Infinite 1D-Path Enhancement on the Triangular Quotient

Project $\mathbb{Z}^3 \to \mathbb{T}$ by $\pi(x, y, z) = (x - z, y - z)$ (kernel $\mathbb{Z} \cdot (1, 1, 1)$), sending the six unit directions of $\mathbb{Z}^3$ bijectively onto the six directions of the triangular lattice $\mathbb{T}$, and subdivide every edge of both graphs at its midpoint so that bond percolation at $p = u^2$ equals subdivided-edge percolation at $u$ (Yu–Wierman 2021; Martineau–Poudevigne-Auboiron–Rax 2025, arXiv:2504.02427, §5).

Tile $\mathbb{T}$ by translates of the 3-vertex triangle cell $T = \{(0, 0), (1, 0), (1, 1)\}$ along $a + b \equiv 0 \pmod 3$. Each cell has 3 internal full edges and 12 external port half-edges (4 per vertex) ending at boundary midpoints; distinct cells have pairwise disjoint fibers in $\mathbb{Z}^3$. Under $\pi$, the three internal edges of $T$ lift to $+e_1, +e_2, +e_3$, so the fiber $\pi^{-1}(T)$ of all internal bonds of $T$ is a single **infinite 1-dimensional path**:
$$\cdots \xrightarrow{+e_3} 0_k \xrightarrow{+e_1} 1_k \xrightarrow{+e_2} 2_k \xrightarrow{+e_3} 0_{k+1} \xrightarrow{+e_1} 1_{k+1} \xrightarrow{+e_2} 2_{k+1} \xrightarrow{+e_3} \cdots.$$

When a cell $T$ is first encountered by the dynamic boundary exploration with nonempty reached port set $A \subseteq \{0, \dots, 11\}$, fix one reached port $a \in A$ (relabelled as port $0$ at vertex $0$ by cell symmetry) and test its physical half-bond (open with probability $u$):
- If port $0$ is **closed** (prob. $1 - u$), no internal bonds of $\pi^{-1}(T)$ are touched; any subsequent open entry at another port uses fresh ordinary single-sheet internal bonds and ports (matching the ordinary distribution conditional on port $0$ closed).
- If port $0$ is **open** (prob. $u$), entering lift $0_{k_0}$, explore the 1D bond path $\pi^{-1}(T)$ in both directions from $0_{k_0}$ until hitting the first closed full bond in each direction, yielding independent geometric lengths $L_+, L_- \sim \mathrm{Geom}(1 - p)$ ($p = u^2$, $\mathbb{P}(L_\pm = m) = (1-p)p^m$):
  - $L_+ = L_- = 0$ (prob. $(1-p)^2$): $0_{k_0}$ is isolated; no edge of type $(1_k, 2_k)$ is revealed, so vertices $\{1, 2\}$ retain an independent fresh bond of prob. $p$, matching the exact ordinary weights $(1-p)^3$ for $\{0\},\{1\},\{2\}$ and $p(1-p)^2$ for $\{0\},\{1,2\}$.
  - $(L_+, L_-) = (1, 0)$ or $(0, 1)$ (prob. $p(1-p)^2$ each): matches exact ordinary weights for $\{0,1\},\{2\}$ and $\{0,2\},\{1\}$.
  - $L_+ + L_- \ge 2$ (total prob. $3p^2 - 2p^3$, exact ordinary probability of $\{0,1,2\}$ connected): all three quotient vertices are reached from $0_{k_0}$ with exact copy counts
    $$n_0 = 1 + \lfloor L_+/3 \rfloor + \lfloor L_-/3 \rfloor, \qquad n_1 = \lfloor (L_+ + 2)/3 \rfloor + \lfloor (L_- + 1)/3 \rfloor, \qquad n_2 = \lfloor (L_+ + 1)/3 \rfloor + \lfloor (L_- + 2)/3 \rfloor.$$
    Testing all $n_i$ distinct physical half-bonds for each of the remaining 11 ports yields mutually independent port openings with probabilities $1 - (1 - u)^{n_0}$ (3 ports at vertex $0$), $1 - (1 - u)^{n_1}$ (4 ports at vertex $1$), and $1 - (1 - u)^{n_2}$ (4 ports at vertex $2$).

For exact finite computation, `run.py` sums $(L_+, L_-)$ over $2 \le L_+ + L_- \le 15$ and conservatively assigns the remaining positive tail probability ($L_+ + L_- > 15$) to ordinary $(n_0, n_1, n_2) = (1, 1, 1)$, which only decreases the augmented partition in the refinement order.

### 2.2 Exact Symmetry-Reduced Integer Max-Flow and Polynomial Threshold Check

Both the ordinary subdivided law $\nu_v$ and the augmented law $\mu_u$ are invariant under the group $G = S_3 \times (S_4 \wr \mathbb{Z}_2)$ (order $6{,}912$) fixing port $0$, permuting $\{1,2,3\}$, permuting $\{4,5,6,7\}$ and $\{8,9,10,11\}$, and swapping vertices $1 \leftrightarrow 2$. The $13{,}203$ supported partitions of the 12 ports decompose into exactly $302$ $G$-orbits. By $G$-averaging of Strassen couplings, $\mu_u \succeq_{\mathrm{st}} \nu_v$ on the 13,203-partition refinement poset holds **if and only if** an upward transport flow exists on the 302-orbit poset along edges $(O_1, O_2)$ where some $p \in O_1$ refines some $q \in O_2$.

Setting $u = 589316594/10^9$ and $v = 589318552/10^9$:
1. Since $f(x) = x^3 - 3x + 1$ strictly decreases on $[0, 1/2]$ and vanishes uniquely at $b = 2\sin(\pi/18) = p_c^{\mathrm{bond}}(\mathbb{T})$ (Wierman 1981), `run.py` certifies $u^2 < b < v^2$ via exact rational signs $f(u^2) > 0$ and $f(v^2) < 0$.
2. `run.py` scales $\nu_v - \mu_u$ by the exact LCM denominator (no rounding), runs exact Python-integer Dinic max-flow on the 302-orbit poset, and independently replays all 307 active upward arcs to assert exact zero flow balance at every orbit node.

Thus dynamic cell-by-cell exploration of $\mathbb{Z}^3$ at bond parameter $p = u^2$ stochastically dominates supercritical bond percolation on $\mathbb{T}$ at $v^2 > p_c^{\mathrm{bond}}(\mathbb{T})$, proving $p_c^{\mathrm{bond}}(\mathbb{Z}^3) \le u^2 = 86823511990940209/250000000000000000 < 34729405/100000000$.

---

## 3. Verification, Performance, and Disclosure

- **Local single-core check:** `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 /usr/bin/time -l python3 -I run.py` completed in **98.6 s** with **1.02 GiB** peak RSS on Apple M5 (well inside the 10-minute / 1-core / 2 GiB CI sandbox).
- **Independent audits passed (0 violations):** AST/sandbox check; 50-digit `mpmath.iv` check of $u^2 < 2\sin(\pi/18) < v^2$; concrete 13,203-partition poset verification of all 10,878 orbit edges and all 13,203 exact probabilities; brute-force exact $\mathbb{Z}^3$ walk audit across all $8{,}453$ $O_h$-canonical length-8 SAWs (50,718 checks across 6 configurations and both tie-break fallbacks); vectorized `int64` vs. naive exact-`Fraction` oracle across $12{,}299$ edges on $C_{\max}=11$ (0 under-approximations); and fault-injection rejections on both bounds.
- **References:**
  - J. C. Wierman, *Bond percolation on honeycomb and triangular lattices*, Adv. Appl. Probab. 13 (1981), 298–313.
  - A. Pönitz and P. Tittmann, *Improved upper bounds for self-avoiding walks in $\mathbb{Z}^d$*, Electron. J. Combin. 7 (2000), R21.
  - S. Martineau and F. Severo, *Strict monotonicity of percolation thresholds under covering maps*, Ann. Probab. 47 (2019), 4116–4136 (arXiv:1803.09686).
  - H. Yu and J. C. Wierman, *An upper bound for the bond percolation threshold of the cubic lattice by a growth-process approach*, J. Appl. Probab. 58 (2021), 884–896.
  - P. A. Gomes, A. Pereira, and R. Sanchis, *Upper bounds for critical probabilities in Bernoulli percolation models*, J. Appl. Probab. 63 (2026), 61–72 (arXiv:2106.10388).
  - S. Martineau, R. Poudevigne-Auboiron, and P. Rax, *Enhancement and strict inequalities for percolation thresholds*, arXiv:2504.02427 (2025).
- **Disclosure:** Method design, exact integer verification code, and independent audits were authored by `@laurilehtinen` with Antigravity (model `gemini-3.1-pro-high`) using Python 3 and NumPy (`mpmath` used only in the external audit script).
