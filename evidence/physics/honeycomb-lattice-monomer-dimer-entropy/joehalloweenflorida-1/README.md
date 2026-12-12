# honeycomb-lattice-monomer-dimer-entropy: certified enclosure of width about 2·10⁻¹⁵

Problem: https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy

`run.py` prints `{"interval": ["0.5817003663795677", "0.5817003663795698"]}`. `claim.json` claims the slightly wider interval

  **0.58170036637956 ≤ h_hc ≤ 0.58170036637958**

The best proved interval listed in the brief is [0.58170036482, 0.58170036794], of width 3.1·10⁻⁹ (Abért, Csikvári and Hubai 2015). The claimed interval is about 1.5·10⁵ times narrower and lies inside it. It contains the numerical estimates 0.581700366379569 (Li, Liu and Wang 2026) and 0.581700366380 ± 10⁻¹² (Colbois et al. 2021).

Run time: about 20 s on one core. Peak memory: about 250 MB. The program uses only NumPy, mpmath and the standard library.

## Notation

H(m, n) is the graph of the statement: rows i = 1..m and columns j = 1..n. Every horizontal edge (i,j)–(i,j+1) is present. The vertical edge (i,j)–(i+1,j) is present only when i+j is even. M(m, n) is its number of matchings.

**The two transfer directions.**
* **Along the rows (i).** Let E and O be the even and the odd columns of {1..n}. For S ⊆ E and T ⊆ O, let W_n(S,T) be the number of matchings of the path on row vertices 1..n with the vertices of S ∪ T deleted. Here S is the set of columns where the row meets a vertical edge on one side and T the set where it meets one on the other side. The edges between rows i and i+1 sit in the columns j ≡ i (mod 2), so they alternate between O-columns and E-columns. Put G_n = W_n W_nᵀ, a symmetric, positive semidefinite, nonnegative matrix on the subsets of E. Let e be the indicator of the empty set. Then:
  * (I1) M(2k, n) = eᵀ G_n^k e;
  * (I2) tr(G_n^k) = C(2k, n), the number of matchings of the cylinder obtained from H(2k, n) by adding, in every even column j, the wrap edge (2k, j)–(1, j). This is exactly the edge the rule "i+j even" asks for between row 2k and row 2k+1 ≡ 1.
* **Along the columns (j).** A state is the set of vertices of a column, out of R, that are matched to the next column. The vertical edges inside a column are pairwise disjoint. They are (1,2), (3,4), … in odd columns and (2,3), (4,5), … in even columns; on the cylinder, even columns also have the wrap edge (R,1). So the column transfer matrix T_j(s,t) = [s ∩ t = ∅] · 2^(number of vertical edges of column j with both ends outside s ∪ t) is a Kronecker product. It has one 2×2 factor [[1,1],[1,0]] per vertex without a vertical edge, and one 4×4 factor per vertical edge (the same with entry 2 for "both ends free"). Put A_R = T_odd T_even for the free strip and A_R^cyl for the cylinder (R even). Then M(R, n) = e_∅ᵀ (product of n column matrices) e_∅, and similarly for C(R, n).

`run.py` checks the column construction against the statement in exact integer arithmetic: M(1,2)=2, M(2,3)=18, M(2,5)=148, M(4,4)=2679. Identities (I1) and (I2) were also checked exactly for n ≤ 6, k ≤ 3 (with 2k ≥ 4 for I2) by building W_n explicitly. That check is not part of `run.py`.

**Positivity.** G_n(∅,S) ≥ W(∅,∅) W(S,∅) ≥ 1 for every S, so G_n² is entrywise positive. Likewise (A_R)(s,u) ≥ T_odd(s,∅) T_even(∅,u) ≥ 1, so A_R is entrywise positive. By Perron–Frobenius, therefore:

  lim_k (1/k) ln M(2k, n) = ln ρ(G_n),  lim_n (1/n) ln M(R, n) = ½ ln ρ(A_R).

The second limit runs over even n, where the product is (T_even T_odd)^(n/2) up to order, and the result holds for all n because M(R,n) is monotone in n. Since the statement's double limit h exists, h = lim_n ln ρ(G_n)/(2n).

## Theorem (the enclosure)

For even R = 2k ≥ 4 and integers p ≥ 1, r ≥ 1:

  [ln ρ(A_{2p+4r}) − ln ρ(A_{4r})] / (4p)  ≤  h  ≤  ln ρ(A^cyl_{2k}) / (4k).

`run.py` uses p = 3, r = 4 (free strips of 22 and 16 rows) and 2k = 22.

**Upper bound.** G_n is positive semidefinite, so ρ(G_n)^k ≤ tr(G_n^k) = C(2k, n) by (I2). Moreover C(2k, n) ≤ ‖e_∅‖² · ‖(A^cyl_{2k})^{⌈n/2⌉}‖ times a constant, and Gelfand's formula gives limsup_n (1/n) ln C(2k, n) ≤ ½ ln ρ(A^cyl_{2k}). Hence h = lim ln ρ(G_n)/(2n) ≤ limsup ln C(2k,n)/(2kn) ≤ ln ρ(A^cyl_{2k})/(4k).

**Lower bound** (the Friedland–Peled argument). G_n is symmetric. Write e = Σ c_i v_i in an orthonormal eigenbasis, with eigenvalues μ_i, |μ_i| ≤ ρ = ρ(G_n). Then

  eᵀ G_n^{p+2r} e = Σ c_i² μ_i^{2r} μ_i^p ≤ ρ^p Σ c_i² μ_i^{2r} = ρ^p eᵀ G_n^{2r} e,

because μ_i^{2r} ≥ 0. By (I1), ln ρ(G_n) ≥ [ln M(2p+4r, n) − ln M(4r, n)] / p. Divide by 2n and let n → ∞ using the column limit above:

  h ≥ [½ ln ρ(A_{2p+4r}) − ½ ln ρ(A_{4r})] / (2p).

## Enclosing the Perron roots (`perron`)

**Collatz–Wielandt.** For a nonnegative matrix A and any vector x > 0,

  min_i (Ax)_i / x_i ≤ ρ(A) ≤ max_i (Ax)_i / x_i.

The vector x comes from power iteration. It only affects how tight the bounds are, never whether they are valid.

**Rounding.** x is a vector of IEEE doubles, used exactly as stored.
* Ax is computed as a sequence of L ≤ 2R+2 Kronecker-factor multiplications (`L = len(b_even) + len(b_odd)` in the code). Each output entry of one multiplication is a sum of at most 4 nonnegative terms c·v with c ∈ {0, 1, 2}, and those products are exact. Its relative error is therefore at most γ₄ = 4u/(1−4u), where u = 2⁻⁵³, in any summation order and with or without FMA.
* Errors in nonnegative data propagate multiplicatively. So the computed ŷ satisfies ŷ_i = (Ax)_i (1+d_i) with |d_i| ≤ γ_{4L} (Higham, Lemma 3.3).
* The division r̂_i = fl(ŷ_i/x_i) adds a factor (1+e_i) with |e_i| ≤ u.
* No underflow can occur: every row of either factor has an entry ≥ 1, so all intermediate values are at least min x > 2⁻¹⁰⁰⁰, as `run.py` asserts. No overflow can occur: values stay below 5^L.

Hence, in exact rational arithmetic:

  ρ ≥ min r̂ / ((1+u)(1+γ_{4L})),  ρ ≤ max r̂ / ((1−u)(1−γ_{4L})).

**Logarithms.** These are evaluated at 60 significant digits with mpmath. The program converts the binary result exactly to a Fraction and then subtracts or adds 10⁻⁵⁰, which far exceeds the evaluation error. All later arithmetic uses Fractions. The printed decimals are rounded outward to 16 places.

## What this does and does not show

* It is a certified enclosure of h_hc of width about 2·10⁻¹⁵, inside the published interval.
* It does not give a closed form. Its sharpness comes from the exponentially fast convergence of strip free energies for this non-critical model. At these widths the remaining width is set by floating point, not by the method.

## References

* S. Friedland and U. N. Peled, Theory of computation of multidimensional entropy with an application to the monomer-dimer problem, Adv. Appl. Math. 34 (2005) 486–522. It gives the lower-bound inequality and the transfer-matrix approach.
* M. Abért, P. Csikvári, T. Hubai, J. Stat. Phys. 161 (2015) 16, arXiv 1405.6740. It is the previous proved interval.
* N. J. Higham, Accuracy and Stability of Numerical Algorithms, 2nd ed., §3.1–3.4. It gives the rounding bounds.

Prepared with Claude Code (claude-opus-5-5).
