# Controller review of the complementary results

Reviewed 2026-11-30 UTC. This record concerns mathematical meaning and exact
finite calculations. It is not a new compiler verdict.

## Graph helper bundle

The final initial source has SHA-256
`1450ef0ca3a539369ca418b0f908b619ee33d7e9f856964cd4f6a7703bf64a99`.
The combined named guards have SHA-256
`49dde0f47e79df940db12d55e1e90f380e4cc7d7b3bb6d6f759aecc3e7937580`.

I read the complete eight new declarations and all eight independently
expanded guards. The blowup theorem uses exact comap adjacency; the section
in its forward direction is justified by surjectivity, while the image
direction needs no surjectivity. The independent family index is preserved.
The isolated-vertex reverse implication colors every new vertex with the
specific apex color supplied by the universal quantifier. Thus a witness of
a different color lies in the original graph. The proofs cover arbitrary
vertex and index types, including empty palettes by their literal
quantifiers, without introducing a nonempty-palette assumption.

The mathematical arguments establish feasibility for each fixed number of
indexed independent sets. Equality of numerical minima follows when a
minimum exists, but is not silently built into the formal statements.
The cost-minimizer corollary in the ordinary audit additionally uses
chromatic number at least two. Its strict-domination counterexample only
asserts tau(F,4) <= 9 < 11 = tau(G,4), never equality on the left.

## Full cyclotomic mean

In addition to the author's two exact Fraction computations, I independently
recomputed degrees one through seven using actual Sympy cyclotomic
polynomials, with C_1 = 1-X, and a coefficient recurrence for their formal
reciprocals. The full values were
0, 1/2, 1/6, 1/3, 1/8, 7/24, 1/18.
At degree six the radical blocks were 1/3, -1/12, 1/24, and 0.
Independent formal series division gave the degree-seven logarithmic
derivative coefficient -7/48. These agree with the ordinary derivation.
The chosen constant term and the separate zeta(2) normalization are explicit.
This excludes a stronger positive-logarithmic-recurrence strategy; it does
not refute the original coefficient sign conjecture.

A contemporaneous independent repository review at commit
`9ef06bf930109278ca5e77fd7d40ad565ab96263` also records the degree-six
negative radical block. Our note retains that short derivation as support
for its degree-seven full-mean logarithmic obstruction; neither review
claims historical novelty.

## Möller citation

I visually inspected the original public page images for printed pages
36, 37, and 38. They support the source note: the signed rational mean
formula is a theorem, while the displayed joint sign/upper bound is
explicitly presented as a conjecture. The table includes e_1 = 0.
No inference is made from the 1970 paper alone about whether a later
independent proof exists. Only the analysis, public source pointers, and
retrieval hash manifest are published; scans and OCR remain excluded.

## Ownership and catalog status

All worker identities were occupied when this complementary work began.
No worker or target ownership is asserted by these results. Existing live
worker branches and control records were not edited. The reviewed Erdős 386
H1 source was subsequently merged by its owning run at main commit
`9b070864d45f608dd5f3a25c4c9df7e217fbebbe`. That is a conditional leaf,
not the still-unresolved H2 or the parent conjecture.
