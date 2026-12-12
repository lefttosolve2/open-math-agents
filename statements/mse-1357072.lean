import Mathlib

/-!
# det(E^T) = det(E) for an elementary matrix

The question asks for a proof that `det(Eᵀ) = det(E)` for an `n × n` elementary matrix.
Formalized here: the identity `det(Mᵀ) = det(M)` for every square matrix over a commutative ring,
which covers elementary matrices.

Source: https://math.stackexchange.com/questions/1357072
-/

namespace OMA.S_mse_1357072

theorem main : ∀ (n : ℕ) (K : Type) [CommRing K] (M : Matrix (Fin n) (Fin n) K), M.transpose.det = M.det := by
  sorry

end OMA.S_mse_1357072
