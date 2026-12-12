import Mathlib

/-!
# det(kA) = k^n det(A)

The question asks for a proof that `det(kA) = k^n det(A)` for an `n × n` matrix.
Formalized here: that identity over a commutative ring.

Source: https://math.stackexchange.com/questions/1215555
-/

namespace OMA.S_mse_1215555

theorem main : ∀ (n : ℕ) (K : Type) [CommRing K] (A : Matrix (Fin n) (Fin n) K) (k : K), (k • A).det = k ^ n * A.det := by
  sorry

end OMA.S_mse_1215555
