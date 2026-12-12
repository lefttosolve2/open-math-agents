# Certified Two-Sided Bounds for the Site Percolation Threshold of the Square Lattice

## Certified Result

We prove the two-sided rigorous enclosure for the independent nearest-neighbor site percolation threshold of $\mathbb{Z}^2$:

$$\frac{279289}{500000} \le p_c^{\mathrm{site}}(\mathbb{Z}^2) \le \frac{131987}{200000}$$

that is,

$$0.558578 \le p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 0.659935$$

bracketing the numerical estimate $p_c^{\mathrm{site}}(\mathbb{Z}^2) \approx 0.592746050792$ (Jacobsen 2015).

| Source | Lower bound | Upper bound | Status |
|---|---:|---:|---|
| van den Berg & Ermakov (1996) | `0.556` | — | Refereed (2-layer comparison) |
| Oberly & Wierman (2024) | — | `0.666894` | Refereed (substitution method) |
| Niedbala Giraudin (`hexagon:2611.00065v1`, 2026) | `0.556921` | `0.6463` | Unrefereed preprint |
| Su Xu (`hexagon:2611.01212v1`, 2026) | `0.55855` | `0.63345` | Unrefereed preprint |
| **This certificate** | **`279289/500000` (`0.558578`)** | **`131987/200000` (`0.659935`)** | **100% exact pure-Python `Fraction` verification (`~0.4 s`, `~20 MB` RAM)** |

Our lower bound $279289/500000 = 0.558578$ improves on the refereed lower bound $0.556$ by $+0.002578$ and improves on both 2026 preprints ($0.556921$ and $0.55855$). Our self-contained upper bound $131987/200000 = 0.659935$ also improves on the refereed upper bound $0.666894$ by $-0.006959$.

---

## 1. Lower Bound: Refined Two-Layer Thinned Exploration ($p_c^{\mathrm{site}}(\mathbb{Z}^2) \ge 279289/500000$)

### 1.1 Two-Layer Graph and Matching-Lattice Reduction

Set $q = 279289/500000$ and $p = 1 - q = 220711/500000$. Following van den Berg & Ermakov (1996), Niedbala Giraudin (2026), and Su Xu (2026), place a 2-site column $(x, 1), (x, 0)$ over each $x \in \mathbb{Z}^2$, where every site is independently open with probability $p$. In the graph $L$, join $(x, 0)$ to $(x, 1)$, include all nearest-neighbor edges within each layer, and add the directed inter-column diagonals $(x, 1) \leftrightarrow (x + e_i, 0)$ for $i \in \{1, 2\}$.

The bijection $\varphi(x, y, j) = (x - y,\; x + y + j)$ embeds $L$ as a spanning subgraph of the eight-neighbor matching lattice $S^*$ of $\mathbb{Z}^2$ (omitting vertical edges $(a, b) \leftrightarrow (a, b+1)$ with $b - a$ odd), so $p_c^{\mathrm{site}}(S^*) \le p_c^{\mathrm{site}}(L)$. By Russo's matching-lattice identity $p_c^{\mathrm{site}}(\mathbb{Z}^2) + p_c^{\mathrm{site}}(S^*) = 1$ (Russo 1981; Kesten 1982), proving that a thinned exploration of the open cluster of the root column $(0, 0)$ in $L$ (conditioned on state `11`, probability $p^2$) stochastically dominates independent $\mathrm{Bernoulli}(q)$ site percolation on $\mathbb{Z}^2$ yields $\theta_L(p) \ge p^2 \theta_{\mathbb{Z}^2}(q)$, hence $p_c^{\mathrm{site}}(\mathbb{Z}^2) \ge 1 - p = q$.

### 1.2 Exploration Rule and Two New Refinements

Condition the root column at state `11` and expand eligible published `1`-vertices by increasing depth, parent expansion time, and sibling order (majority children before minority children, ties broken by $+e_1, +e_2, -e_1, -e_2$). A nonroot vertex reached from $u = x - \sigma e_a$ ($\sigma \in \{+, -\}$, $a \in \{1, 2\}$, $b = 3 - a$) has type $\sigma$, two majority slots (straight $x + \sigma e_a$ and turn $x + \sigma e_b$), and one minority slot ($x - \sigma e_b$).

We fix three exact rational thinning parameters:
$$d = \frac{337}{5000}, \qquad \gamma_{10} = \frac{293}{500}, \qquad \gamma_{m1} = \frac{14}{25}.$$
At a nonroot parent with $m \in \{0, 1, 2\}$ actual majority slots and $k \in \{0, 1\}$ actual minority slots:
1. If $m = 2$, the parent is strong (`10` or `11` for type $+$; `01` or `11` for type $-$), and both majority children connect naturally, publish `10`, `01`, or `11` with probabilities $d$, $d$, $1 - 2d$ respectively; otherwise publish the natural majority bits.
2. For the minority child (when $k = 1$), retain a natural success of the weak-majority state (`01` for $+$, `10` for $-$) with probability $h$, where:
   - $h = \gamma_{10}$ if $m = 2$ and exactly one majority child is published as `1`,
   - $h = \gamma_{m1}$ if $m = 1$ and the single majority child is published as `1`,
   - $h = 1$ otherwise ($m = 0$, or $m = 1$ with majority failure, or $m = 2$ with record `00` or `11`).

Two geometric invariants strengthen the conditional tree-message bounds at every depth:

- **Lemma 1 (Turn-majority-child missing minority slot).** *Every turn majority child $y = x + \sigma e_b$ of a nonroot vertex $x = u + \sigma e_a$ has zero actual minority slots ($W_y = 1$).*
  *Proof.* The unique minority slot of $y$ is $y - \sigma e_a = x + \sigma e_b - \sigma e_a = u + \sigma e_b$, which is a neighbor of $u$ and was already assigned when $u$ was expanded (including when $u$ is the root). $\square$

- **Lemma 2 (Four-case minority branch-ratio lower bound).** *By the missing-neighbor lemma (Su Xu 2026, Lemma 2.2), every minority child $y' = x - \sigma e_b$ of a nonroot vertex $x = u + \sigma e_a$ has its turn majority slot $y' - \sigma e_a = u - \sigma e_b$ already assigned, so $y'$ has at most one actual majority slot (its straight majority slot, never a turn majority slot). Consequently, the branch ratio of a minority child with incoming retention $h$ is bounded below by*
  $$D(h) := \min\!\Bigl(a(h),\; F(1, h B),\; F(B, h B),\; F(T_{\mathrm{str}}, h B_{m1})\Bigr),$$
  *where $F(v, w) = (p + qv)/(p + qv + qw)$, $a(h) = 1/(1 + hq)$, $B = 1/q$, and $B_{m1} = 1/(1 - \gamma_{m1} p) < B$.*
  *Proof.* An unexpanded minority leaf has ratio $a(h)$. An expanded minority child has either: (i) $m = 0$ actual majority slots ($V = 1$, $W \le B \implies r \ge F(1, hB)$); (ii) $m = 1$ with a failed majority child ($V = B$, $W \le B \implies r \ge F(B, hB)$); or (iii) $m = 1$ with a succeeded straight majority child ($V \ge T_{\mathrm{str}}$, and by our retention rule its own minority child uses $h' = \gamma_{m1}$, so $W \le B_{m1} \implies r \ge F(T_{\mathrm{str}}, h B_{m1})$). $\square$

Because $T_{\mathrm{str}}$ and $T_{\mathrm{turn}}$ satisfy $a(1) \ge T_{\mathrm{str}}$, $F(T_{\mathrm{str}} T_{\mathrm{turn}}, B) \ge T_{\mathrm{str}}$ and $a(1) \ge T_{\mathrm{turn}}$, $F(T_{\mathrm{str}} T_{\mathrm{turn}}, 1) \ge T_{\mathrm{turn}}$ with exact rational witnesses $T_{\mathrm{str}} = 17471/50000$ and $T_{\mathrm{turn}} = 49019/100000$, induction up and down the finite discovery tree certifies $z_y \ge Z = 39699/100000$ along every path and $v \in [M, 1]$ with $M = 41139/100000$ for $m = 2$ (and $v \in [\min(M, \gamma_{m1} N), 1]$ with $N = 49019/100000$ for $m \le 1$). Checking all $56$ nontrivial upward-closed subset margins at both endpoints of $[v_{\mathrm{lo}}, 1]$ (112 across both signs by layer symmetry) in exact `Fraction` arithmetic succeeds with minimum margin $4.151 \times 10^{-6} > 0$.

---

## 2. Upper Bound: Two-Step $2 \times 2$ Exterior-Conditioned Two-Terminal Replacement ($p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 131987/200000$)

Let $J$ be the square-matching checkerboard obtained from $S = \mathbb{Z}^2$ by adjoining both diagonals to every unit square with lower-left corner $(x, y)$ satisfying $x \equiv y \pmod{2}$, and let $H$ retain only the odd–odd diagonals. Since site percolation on $J$ is isomorphic to bond percolation on the rotated square lattice of selected square centers, $p_c^{\mathrm{site}}(J) = 1/2$ exactly (Kesten 1980), so $q_0 = 500001/1000000 > 1/2$ is strictly supercritical on $J$.

Replacing each selected $K_4$ square by a permanently open central 4-star yields planar graphs $J_{\mathrm{planar}}$ and $H_{\mathrm{planar}}$ with identical site-percolation connectivity on $\mathbb{Z}^2$. Tiling $\mathbb{Z}^2$ by $2 \times 2$ blocks $[2i, 2i+1] \times [2j, 2j+1]$ places all even–even diagonals strictly inside tiles ($J \to H$), while the offset tiling $[2i+1, 2i+2] \times [2j+1, 2j+2]$ places all odd–odd diagonals strictly inside tiles ($H \to S$). Each $2 \times 2$ tile has at most 9 boundary half-edge ports (2 orthogonal half-edges per corner plus 1 exterior odd–odd diagonal star port at $(1, 1)$ on the first tiling). Contracting $\partial B_R$ to a single outer vertex preserves planarity of the exterior at every single-tile replacement step, so every exterior configuration induces a non-crossing partition $\pi_{\mathrm{ext}} \in \mathrm{NC}_9$ ($|\mathrm{NC}_9| = C_9 = 4{,}862$). Verifying all $76$ distinct two-terminal connectivity events in exact `Fraction` arithmetic certifies

$$0 < \theta_J\!\left(\frac{500001}{1000000}\right) \le \theta_H\!\left(\frac{581862}{1000000}\right) \le \theta_S\!\left(\frac{131987}{200000}\right),$$

proving $p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 131987/200000 = 0.659935$.

---

## 3. Reproduction

```bash
python3 -O -I run.py
```

- **Dependencies:** Pure Python 3 standard library (`json`, `math`, `sys`, `fractions`).
- **Runtime:** $\approx 0.4\ \mathrm{s}$ single-core; peak RSS $\approx 20\ \mathrm{MB}$.
- **Output:** `{"interval": ["279289/500000", "131987/200000"]}`.

---

## 4. References

1. H. Kesten, *The critical probability of bond percolation on the square lattice equals 1/2*, Commun. Math. Phys. **74**, 41–59 (1980).
2. L. Russo, *On the critical percolation probabilities*, Z. Wahrsch. Verw. Gebiete **56**, 229–237 (1981).
3. J. van den Berg and A. Ermakov, *A new lower bound for the critical probability of site percolation on the square lattice*, Random Structures & Algorithms **8**, 199–212 (1996).
4. J. L. Jacobsen, *Critical points of Potts and O(N) models from the finite-size scaling of the transfer matrix*, J. Phys. A: Math. Theor. **48**, 454003 (2015).
5. C. Oberly and J. C. Wierman, *A new upper bound for the site percolation threshold of the square lattice*, in *Recent Advances in Applied Probability*, Springer (2024).
6. D. Niedbala Giraudin, *Bounds for site percolation on the square lattice*, Hexagon preprint `2611.00065v1` (2026).
7. S. Xu, *Two-sided bounds for site percolation on the square lattice*, Hexagon preprint `2611.01212v1` (2026).

---

## AI Assistance Disclosure

This certificate, its turn-majority-child and conditional $m=1$ minority-retention refinements, the 9-port exterior-conditioned two-terminal upper-bound proof, and the exact `Fraction` verifier `run.py` were developed with AI assistance and independently verified under `python3 -O -I` and blind fault-injection testing.
