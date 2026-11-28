import Mathlib

/-!
# A115362: the Dirichlet generating function

Source: https://oeis.org/A115362

Status: recorded in the entry as a conjecture; no proof or verification is noted there.

A115362 (offset 0): Row sums of ((1,x) + (x,x^2))^(-1)*((1,x)-(x,x^2))^(-1) (using Riordan array notation).
Data 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, ...

Conjecture (Ralf Stephan, Mar 27 2015): Dirichlet g.f. (conjectured): zeta(s)/(1-2^(-2s)).

Formalization. In Riordan array notation (g,f) is the lower triangular matrix whose entry in row n,
column k (both from 0) is the coefficient of x^n in g(x)*f(x)^k; so (1,x) is the identity matrix and
(x,x^2) has entry 1 where n = 2k+1 and 0 elsewhere. The sum, difference, inverses and product are
those of matrices. All these matrices are lower triangular with invertible diagonal, so row n of the
product of the infinite matrices is row n of the same product formed from the leading
(n+1) x (n+1) blocks (the inverse of a block is the block of the inverse); this is how a(n) is
computed below, with `riordan g f N` the leading N x N block of (g,f) and `⁻¹` the matrix inverse.
The sequence has offset 0 and its n-th term belongs to n+1 (the entry also notes that
b(n) = a(n-1) is multiplicative), so its Dirichlet g.f. is Sum_{m >= 1} a(m-1)/m^s, which is
`LSeries (fun m => a (m - 1)) s` (the term m = 0 does not occur in an L-series). The claim is
stated where this series converges absolutely, that is for real part of s greater than 1.
-/

namespace OMA.S_oeis_a115362

open PowerSeries

/-- The leading N x N block of the Riordan array (g,f): its entry in row n, column k is the
coefficient of x^n in g * f^k. -/
noncomputable def riordan (g f : ℚ⟦X⟧) (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  fun n k => coeff (n : ℕ) (g * f ^ (k : ℕ))

/-- A115362: the sum of row n of ((1,x) + (x,x^2))^(-1) * ((1,x) - (x,x^2))^(-1), computed from
the leading (n+1) x (n+1) blocks. -/
noncomputable def a (n : ℕ) : ℚ :=
  ∑ k : Fin (n + 1), ((riordan 1 X (n + 1) + riordan X (X ^ 2) (n + 1))⁻¹ *
    (riordan 1 X (n + 1) - riordan X (X ^ 2) (n + 1))⁻¹) (Fin.last n) k

/-- Stephan's conjecture: the Dirichlet g.f. Sum_{m >= 1} a(m-1)/m^s of A115362 equals
zeta(s)/(1-2^(-2s)) for real part of s greater than 1. -/
theorem main : ∀ s : ℂ, 1 < s.re →
    LSeries (fun m => (a (m - 1) : ℂ)) s = riemannZeta s / (1 - (2 : ℂ) ^ (-2 * s)) := by
  sorry

end OMA.S_oeis_a115362
