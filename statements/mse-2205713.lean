import Mathlib

/-!
# A 2×2 matrix with a repeated eigenvalue c satisfies (A − cI)² = 0

The question: if `A` is a `2 × 2` matrix with repeated eigenvalue `c`, show `(A − cI)² = 0`. Formalized over `ℂ` with "repeated eigenvalue `c`" as `charpoly A = (X − c)²`. Evaluating the characteristic polynomial at `A` gives the claim.

Source: https://math.stackexchange.com/questions/2205713
-/

namespace OMA.S_mse_2205713

theorem main : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ), A.charpoly = (Polynomial.X - Polynomial.C c) ^ 2 → (A - c • 1) ^ 2 = 0 := by
  sorry

end OMA.S_mse_2205713
