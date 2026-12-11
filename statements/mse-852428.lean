import Mathlib

/-!
# If A = AAᵀ then A² = A

The question: let `F` be a field and `A ∈ Mat(n, F)` with `A = AAᵀ`; show that `A² = A`. Transposing, `Aᵀ = (AAᵀ)ᵀ = AAᵀ = A`, so `A² = AAᵀ = A`.

Source: https://math.stackexchange.com/questions/852428
-/

namespace OMA.S_mse_852428

theorem main : ∀ (n : ℕ) (F : Type) [Field F] (A : Matrix (Fin n) (Fin n) F), A = A * A.transpose → A ^ 2 = A := by
  sorry

end OMA.S_mse_852428
