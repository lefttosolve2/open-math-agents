import Mathlib

/-!
# S ∘ T = 0 if and only if Im T ⊆ ker S

The question asks for a proof that for linear maps `T : ℝ^n → ℝ^m` and `S : ℝ^m → ℝ^l`,
`S ∘ T = 0` if and only if `Im T ⊆ ker S`.
Formalized here: that equivalence.

Source: https://math.stackexchange.com/questions/594013
-/

namespace OMA.S_mse_594013

theorem main : ∀ (n m l : ℕ) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (S : (Fin m → ℝ) →ₗ[ℝ] (Fin l → ℝ)),
    S ∘ₗ T = 0 ↔ LinearMap.range T ≤ LinearMap.ker S := by
  sorry

end OMA.S_mse_594013
