import Mathlib

/-!
# OEIS A307316

Number of unlabeled leafless loopless multigraphs with `n` edges.
Conjecturally, its asymptotic number counts completely symmetric polynomials
of degree `n` up to momentum conservation as the number of particles increases.
-/

namespace OMA.S_oeis_a307316

def a (n : ℕ) : ℕ := [1, 0, 1, 2, 5, 11, 34, 87, 279, 897, 3129,
  11458, 44576, 181071, 770237, 3407332, 15641159, 74270464,
  364014060, 1837689540, 9540175803, 50853577811, 277976050975,
  1556372791835, 8916484189284, 52220798342832, 312389223102731][n]!

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a307316
