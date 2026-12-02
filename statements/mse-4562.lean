import Mathlib

/-!
# If a < b for all a ∈ A, b ∈ B then sup A ≤ inf B

The question asks how to prove that `a < b` for all `a ∈ A`, `b ∈ B` implies `sup A ≤ inf B`.
Formalized here for nonempty sets of reals.

Source: https://math.stackexchange.com/questions/4562
-/

namespace OMA.S_mse_4562

theorem main : ∀ A B : Set ℝ, A.Nonempty → B.Nonempty → (∀ a ∈ A, ∀ b ∈ B, a < b) → sSup A ≤ sInf B := by
  sorry

end OMA.S_mse_4562
