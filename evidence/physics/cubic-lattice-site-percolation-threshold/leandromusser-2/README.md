# Rigorous upper bound $p_c^{\mathrm{site}}(\mathbb{Z}^3) \le 54/125 = 0.432$

For independent nearest-neighbour site percolation on the infinite simple cubic lattice $\mathbb{Z}^3$, we certify the rigorous enclosure

$$
\frac{12613}{50000} = 0.25226 < p_c^{\mathrm{site}}(\mathbb{Z}^3) \le \frac{54}{125} = 0.432.
$$

This improves the best prior rigorous upper bound (`349/800 = 0.43625` in PR #221404 and `0.4427` in Ashton 2026) by `0.00425`, while verifying the published lower bound `12613/50000` (Georgakopoulos & Panagiotis 2023; Barequet & Shalah 2022) in exact integer arithmetic.

## Method: Full-union $3\times 3\times 3$ block renormalization + Möbius-SOS

Tile $\mathbb{Z}^3$ by disjoint $3\times 3\times 3$ blocks $B_v = 3v + \{0,1,2\}^3$ ($v \in \mathbb{Z}^3$). Condition on the origin block $B_0$ being all open (probability $p^{27} > 0$) and explore macro-vertices $v \in \mathbb{Z}^3$ in breadth-first order, testing each fresh neighbor block $B_w$ at most once.

When an active parent block $B_u$ offers a nonempty subset $U \subseteq F_{u \to w}$ on the entry face of a fresh block $B_w$ (every site in $U$ is adjacent to an open site of $B_u$ already connected to $B_0$), define:

1. **Full reachable union $C(\omega, U)$:** Let $C(\omega, U) = \bigcup\{C_j : C_j \cap U \ne \emptyset\}$ be the union of *all* open nearest-neighbour connected components of $B_w$ intersecting $U$. By induction, every site in $C(\omega, U)$ is connected by an open path to $B_0$. Unlike single-largest-component rules, this eliminates tie-breaking loss and retains all secondary components touching $U$.
2. **Exit-quality score event $A_U$:** Let $T_0, \dots, T_4$ be the traces of $C(\omega, U)$ on the five remaining faces of $B_w$. Assign each face trace a fixed $D_4$-invariant integer weight $W(T) \in \{0, \dots, 20\}$ and define the block score $S(C(\omega, U)) = \sum_{f=0}^4 W(T_f)$. The fresh block succeeds ($A_U$ holds) iff $S(C(\omega, U)) \ge \tau(U)$, where $\tau(U) \in \{32, 36, 40\}$ depends only on the $D_4$-symmetry class of $U$ (default $32$; $36$ for 12 sparse classes; $40$ for the single-corner class).

## Finite stochastic domination & bootstrap chain

Let $r(U) = \Pr_p(A_U)$. Because each fresh block is tested only once and its internal configuration $\omega$ is independent of all previously explored blocks, conditioned on the exploration history and on $A_U$, the five potential child indicators $(I_0, \dots, I_4)$ follow the mixture of product laws $\bigotimes_{f=0}^4 \mathrm{Bernoulli}(r(T_f))$. By Strassen's finite stochastic domination theorem on $\{0,1\}^5$, the joint child vector dominates $\mathrm{Bernoulli}(q)^{\otimes 5}$ whenever for every nonempty $U$ (101 $D_4$-classes) and every nontrivial increasing event $E \subseteq \{0,1\}^5$ (all 7,579 Dedekind events $M(5) - 2$):

$$
\Pr_p(A_U,\; \text{child vector} \in E) \ge r(U)\,\Pr\bigl(\mathrm{Bernoulli}(q)^{\otimes 5} \in E\bigr),
$$

together with the root check $r(\text{full face}) \ge q$. Starting from Campanino & Russo (1985), $p_c^{\mathrm{site}}(\mathbb{Z}^3) < 1/2$, we certify the 5-link bootstrap chain

$$
\frac{1}{2} \;\to\; \frac{93}{200} \;\to\; \frac{89}{200} \;\to\; \frac{109}{250} \;\to\; \frac{173}{400} \;\to\; \frac{54}{125} = 0.432.
$$

## Exact integer arithmetic & Möbius-SOS verification

- **Complete $2^{27}$ enumeration:** The $512^2$ pairs of the first two $x$-planes are partitioned into 33,153 $D_4$-orbits, each paired with all 512 masks of the third plane. The code checks $\sum_k \text{total}_k = \binom{27}{k}$ for every $k = 0, \dots, 27$.
- **Exact Möbius inversion on entry components:** For a configuration $\omega$ with $k \le 5$ components $C_1, \dots, C_k$ meeting $x=0$ in disjoint footprints $E_1, \dots, E_k$, each nonempty subset $J \subseteq \{1,\dots,k\}$ satisfies $\mathbf{1}[M(\omega, U) = J] = \sum_{I \subseteq J} (-1)^{|J|-|I|} \mathbf{1}[U \subseteq \{0..8\} \setminus \bigcup_{j \notin I} E_j]$. Applying this linear integer identity followed by a 9-bit superset sum-over-subsets (SOS) transform and $D_4$-symmetrization yields the exact census $r(U)$ and exact lower-bounded joint atom masses for all 511 masks $U$ simultaneously.
- **Directed integer rounding:** Child rates are floored to units of $2^{-18}$ and configuration masses to units of $2^{-45}$, with both branches of all five Bernoulli splits rounded down in signed 64-bit integer arithmetic (overflow-checked before execution). All 7,579 increasing-event inequalities are checked in exact Python arbitrary-precision integers.
- **Published lower bound:** Verifies $b^b 2000^a > a^a (b-a)^{b-a} 18767^a$ for $a/b = 12613/50000$ in exact integer arithmetic (Georgakopoulos & Panagiotis 2023; Barequet & Shalah 2022).

## Reproduction

```bash
python3 -I run.py
```

Uses only Python standard library and `numpy` (single core, < 150 MB RAM, ~2 minutes wall time).
