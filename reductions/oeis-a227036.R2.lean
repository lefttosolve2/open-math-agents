import OMAStatements.S_oeis_a227036

/-!
Reduction oeis-a227036.R2 of A227036: Expansion of 2*(1+x^2)/((1-x)*(1-x-2*x^3)).

Verrill, "On the Boundary of the Harter-Heighway dragon curve" (arXiv:2407.17326),
Theorem 1 and its proof introduce the L-system counting matrix `M` of the boundary
of the polyomino S_n and the vector `(1,1,3,3,2)` of per-letter segment weights, and
prove that
  b_n = (1,1,3,3,2) M^n (1,0,0,0,0)^T
is the number of unit segments on the left side of the n-th dragon iterand, with
b_n = a_{n-1} for n >= 1, where a is this OEIS sequence.

`H1` below is that published arithmetic theorem, stated for `M` exactly as in the
paper.  `H2` is the geometric bridge still missing: the dual-grid exterior perimeter
of `dragonEdges n` (the definition in the OEIS statement) equals the same boundary
count.  `main` composes the two.
-/

namespace OMA.R_oeis_a227036_R2

open OMA.S_oeis_a227036

open scoped Matrix BigOperators

/-- Verrill (2024), Theorem 1: the left-boundary segment count `b_{n+1}` given by the
L-system matrix equals the OEIS sequence A227036 at `n`. -/
def H1 : Prop := ∀ n : ℕ,
  (∑ i : Fin 5, (![1, 1, 3, 3, 2] : Fin 5 → ℤ) i *
    ((!![1, 0, 0, 0, 1; 1, 0, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 1, 1; 0, 1, 1, 0, 0] :
      Matrix (Fin 5) (Fin 5) ℤ) ^ (n + 1)) i (0 : Fin 5)) = a227036 n

/-- The open bridge: the perimeter of the dual-grid complement of `dragonEdges n`
equals Verrill's left-boundary segment count `b_{n+1}`. -/
def H2 : Prop := ∀ n : ℕ,
  (dragonPerimeter n : ℤ) =
  (∑ i : Fin 5, (![1, 1, 3, 3, 2] : Fin 5 → ℤ) i *
    ((!![1, 0, 0, 0, 1; 1, 0, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 1, 1; 0, 1, 1, 0, 0] :
      Matrix (Fin 5) (Fin 5) ℤ) ^ (n + 1)) i (0 : Fin 5))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227036.main := by
  intro h1 h2 n
  rw [← h1 n]
  exact h2 n

end OMA.R_oeis_a227036_R2
