# henon-map-topological-entropy: certified upper bound h ≤ 0.657 < log 2

Problem: https://lefttosolve.com/physics/p/henon-map-topological-entropy

`run.py` prints `{"interval": ["46469/100000", "657/1000"]}`.

* **Upper end 657/1000 (new, certified by `run.py`).** h = h_top(H|K) ≤ 0.657 for H(x, y) = (1 + y − a x², b x), a = 7/5, b = 3/10. This is below log 2 = 0.6931…, which is the only rigorous upper bound listed in the brief.
* **Lower end 46469/100000.** This is the rigorous bound of Newhouse, Berz, Grote and Makino (Contemp. Math. 469, 2008), as the brief allows. It is quoted, not recomputed.

Run time: about 6 s on one core. Peak memory: about 1.1 GB. The program uses only NumPy, mpmath and the standard library. Every float computation that the proof depends on is rounded outward. The program never trusts a float approximation.

## The argument

Below, λ₁(μ) is the top Lyapunov exponent of an ergodic invariant measure μ. It equals lim (1/n) log ‖DHⁿ(z)‖ for μ-a.e. z (Furstenberg–Kesten / Oseledets).

### 1. Reduction to Lyapunov exponents

**Variational principle.** K is compact and invariant, so h = sup h_μ over the ergodic H-invariant probability measures μ on K.

**Ruelle's inequality.** H is a C^∞ diffeomorphism and μ has compact support, so h_μ ≤ λ₁(μ)⁺ + λ₂(μ)⁺. The proof of the inequality uses only DH on a neighbourhood of supp μ. Since det DH = −b, λ₁ + λ₂ = log(3/10) < 0, so λ₂ < 0. Hence h_μ ≤ max(λ₁(μ), 0).

It therefore suffices to show that every ergodic μ on K either is the Dirac mass at the saddle fixed point P₂, with entropy 0, or has λ₁(μ) ≤ 0.657.

### 2. Lemma 1: K lies in the square S = [−3/2, 3/2] × [−1/2, 1/2]

The x-coordinates of an orbit satisfy x_{n+1} = 1 + b x_{n−1} − a x_n².

Put R = 1.43 and g = aR² − (1+b)R − 1 = 0.00386 > 0. For |s| ≥ R we have a s² − (1+b)|s| − 1 ≥ g, because the left side increases for |s| ≥ (1+b)/(2a).

**Case 1: |x_n| ≥ R and |x_n| ≥ |x_{n−1}|.** Then |x_{n+1}| ≥ a x_n² − 1 − b|x_n| ≥ |x_n| + g. By induction the forward orbit is unbounded.

**Case 2: |x_n| ≥ R and |x_{n−1}| > |x_n|.** Then |x_{n−2}| = |x_n − 1 + a x_{n−1}²|/b ≥ (a x_{n−1}² − 1 − |x_{n−1}|)/b ≥ |x_{n−1}| + g/b. By induction the backward orbit is unbounded.

So a bounded orbit has |x_n| < 1.43 for every n. Consequently |y_n| = b|x_{n−1}| < 0.429, and K ⊂ S.

### 3. Lemma 2: outer cover of K (`cover`)

S is divided into a dyadic grid. The first grid has cells of width 1/8 (in x) by 1/32 (in y); each of the 8 levels halves both, down to 2⁻¹⁰ by 2⁻¹².

At each level the program repeatedly deletes every cell C for which either:
* the interval enclosure of H(C) meets no remaining cell, or
* the interval enclosure of H⁻¹(C) meets no remaining cell.

It uses H⁻¹(x′, y′) = (y′/b, x′ − 1 + a(y′/b)²). The children of the surviving cells start the next level.

**Claim: K is contained in the union of the surviving cells.** Suppose z ∈ K lies only in deleted cells. Let τ(z) be the latest deletion time among the cells containing z, and let C be the cell deleted at time τ(z).

Say C was deleted for its image. Every cell containing H(z) meets the enclosure of H(C), so each was deleted before C or was never alive. Cells that were never alive contain no point of K, by the previous level and Lemma 1. So τ(H(z)) < τ(z).

Repeating this along the orbit (forward or backward, depending on the reason for the deletion) gives an infinite strictly decreasing sequence of natural numbers. That is impossible.

The final cover has 71,180 boxes.

### 4. Lemma 3: the box graph

There is an edge i → j whenever box j meets the enclosure of H(Bᵢ). For an orbit of a point of K, choose any box containing each orbit point. Consecutive choices are then joined by edges.

The program computes the strongly connected components with Tarjan's algorithm. A box lies on a cycle exactly when its component has more than one box or the box has a self-loop. Only two such components occur:
* a main component of 64,735 boxes;
* the component of P₂ = (x*, b x*), where x* = (−(1−b) − √((1−b)² + 4a))/(2a) ≈ −1.1314. It has 2 boxes.

**Every ergodic μ lives in the boxes of a single nontrivial component.** Take a μ-generic point. Its box path crosses between components only finitely often, because the components form a directed acyclic graph. So the path eventually stays in one component Σ. By Birkhoff's theorem, applied to the indicator of the closed set U_Σ (the union of Σ's boxes), μ(U_Σ) = 1.

### 5. Lemma 4: P₂'s component carries only the Dirac mass at P₂ (`cone_check`, mpmath interval arithmetic)

Take two points z, z′ whose whole orbits stay in U, the union of P₂'s boxes. Their differences satisfy d_{k+1} = A d_k exactly, with

  A = [[−a(x+x′), 1], [b, 0]],  where (x+x′)/2 lies in the x-range of U.

This holds because x² − x′² = (x+x′)(x−x′).

Work in the eigenbasis (e_u, e_s) of DH(P₂). With intervals covering every A of that form, write C = E⁻¹AE and D = E⁻¹A⁻¹E. The program checks:
* |C₁₁| − |C₁₂| > 1 and |C₁₁| − |C₁₂| ≥ |C₂₁| + |C₂₂|;
* |D₂₂| − |D₂₁| > 1 and |D₂₂| − |D₂₁| ≥ |D₁₁| + |D₁₂|.

Every nonzero d lies in the cone |d_s| ≤ |d_u| or in the cone |d_u| ≤ |d_s|. In the first cone, forward iterates of d grow geometrically. In the second, backward iterates do. Both contradict the orbits staying in the bounded set U. So the maximal invariant set of U is {P₂}, and any μ with μ(U) = 1 is δ_{P₂}, with h_μ = 0.

### 6. Lemma 5: λ₁(μ) ≤ 0.657 on the main component

**Metrics.** Each box i gets an invertible matrix M_i and the norm ‖v‖_i = ‖M_i v‖_∞. The program takes M_i⁻¹ = P_i, whose columns are approximate unstable and stable directions taken from a sample orbit. It encloses M_i = P_i⁻¹ rigorously using the residual bound |P⁻¹ − P̃⁻¹| ≤ r/(1−r)·‖P̃⁻¹‖_∞ entrywise, where r ≥ ‖I − P̃⁻¹P‖_∞. Any invertible choice of M_i keeps the proof valid; the choice only affects whether the check succeeds.

**Edges.** For each edge e = (i → j) the program encloses the set {DH(z) : z ∈ B_i}, using DH = [[−2a x, 1], [b, 0]] with x ranging over the box. It then bounds

  w_e ≥ log sup ‖M_j DH(z) M_i⁻¹‖_∞.

**Elimination.** Near the folds of the attractor (homoclinic tangencies) no box-wise metric is good. So 519 boxes with an incident weight above 1.4 are eliminated, as in Kron reduction.

* Each in-edge i → k and out-edge k → j of an eliminated box k is replaced by an edge i → j. It carries the enclosure of the product DH(B_k)·DH(B_i) and has length ℓ = 2.
* Lengths add along longer chains. Parallel edges take the interval hull of their matrices and the smaller length.
* A box that has a self-loop when its turn comes is kept, so the eliminated boxes contain no cycle.

The resulting graph contains, for every path of the original graph between kept boxes through eliminated ones, an edge whose matrix set contains the product of derivatives along that path.

**Certificate.** Potentials φ come from longest-path relaxation (Bellman–Ford), which converges in 7 rounds. The program then checks on every one of the 416,390 edges that

  w_e − Λ ℓ_e + φ_src − φ_dst ≤ −5·10⁻⁹,  with Λ = 657/1000.

**Conclusion.** Take a generic orbit of μ in the main component. Split its compressed path into edges e₁, …, e_m with lengths summing to n, plus bounded pieces at the ends. Submultiplicativity of the box norms gives

  log ‖DHⁿ(z)‖ ≤ const + Σ w_{e_k} ≤ const + Λ n + φ_end − φ_start.

The potentials take finitely many values, so λ₁(μ) ≤ Λ.

### Conclusion

h ≤ max(0, 0.657) = 0.657.

## Rigour of the arithmetic

* **Parameters.** 7/5 and 3/10 are enclosed between adjacent floats, and the script asserts this with `Fraction`.
* **Box images and preimages.** Box corners are exact dyadic numbers. Every operation is rounded outward with `nextafter`. When converting a range to grid indices, every closed cell that could meet the range is included, so cells touching only at a boundary are covered too.
* **2×2 products.** These use midpoint–radius arithmetic (Rump). The radius includes |A_m|B_r + A_r|B_m| + A_rB_r plus 4u|A_m||B_m| for the rounding of the midpoint product, and is then inflated by a factor (1 + 10⁻¹²).
* **Norms and logarithms.** Norm bounds are rounded up. 10⁻¹² is added to each logarithm, which is far larger than the error of `np.log`. The potential check keeps a margin of 5·10⁻⁹ per edge. The float evaluation error of that check is below 10⁻¹³. Since ℓ ≥ 1, the bound proved is in fact below 0.657 − 5·10⁻⁹.
* **Cone conditions.** These are evaluated in mpmath interval arithmetic at 30 digits.
* **Heuristic parts.** The sample orbit, the directions, the elimination threshold, the order of elimination and the potentials are heuristic. Each is checked, so it can only make the check fail; it can never make a wrong bound pass.

## Independent checks (not part of `run.py`)

**True-orbit tests.** These used a debug copy of `run.py` that saves its internal arrays, and an orbit computed at 40 digits.
* 200,000 consecutive points: all lie in the cover, every step is an edge of the graph, and the true ‖M_j DH(z) M_i⁻¹‖_∞ never exceeds e^{w_e}. The largest log-ratio was −2.6·10⁻⁸.
* 297,588 compressed segments through eliminated boxes: every one has its composite edge, and the bound held on every one.
* The mean log-norm per step along the orbit is 0.424, consistent with the known Lyapunov exponent of the attractor (≈ 0.42).

**Sensitivity to Λ.** The certificate fails for Λ = 0.650 and 0.655 and passes for 0.656 and above. That matches theory: the fixed point P₁ = (x₁, b x₁) of the attractor, with x₁ ≈ 0.6314, has unstable eigenvalue −1.9237, and log 1.9237 = 0.6543. P₁'s exponent is therefore a lower limit for any bound of this kind. 0.657 is claimed to leave a margin across platforms.

## What this does and does not show

* It is a certified upper bound h ≤ 0.657 for the topological entropy of H on K. That is an improvement on the bound log 2.
* It does not determine h. The interval [0.46469, 0.657] remains.
* The method bounds the entropy by the largest Lyapunov exponent among invariant measures. It cannot go below about 0.6543, because of the fixed point P₁, while numerical estimates put h near 0.4649.

## References

* Hénon map open problems, Banff list, arXiv 2312.03907, §7.2.1, Question 29.
* Ruelle, An inequality for the entropy of differentiable maps, Bol. Soc. Brasil. Mat. 9 (1978).
* Newhouse, Berz, Grote, Makino, Contemp. Math. 469 (2008), for the lower end.
* Rump, Fast and parallel interval arithmetic, BIT 39 (1999), for midpoint–radius arithmetic.

Prepared with Claude Code (claude-opus-5-5).
