import Mathlib

/-!
# If (A³ + I)(A − I) = 0 and A⁴ = I, then det A = ±1

The question: `A ∈ M_n(ℂ)` satisfies `(A³ + I)(A − I) = 0` and `A⁴ = I`; show that `det A = ±1`. The identity `A² − I = (I − A)(A⁴ − I) + A(A³ + I)(A − I)` gives `A² = I`, so `(det A)² = 1`.

Source: https://math.stackexchange.com/questions/2902651
-/

namespace OMA.S_mse_2902651

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), (A ^ 3 + 1) * (A - 1) = 0 → A ^ 4 = 1 → A.det = 1 ∨ A.det = -1 := by
  sorry

end OMA.S_mse_2902651
