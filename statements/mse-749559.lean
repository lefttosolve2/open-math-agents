import Mathlib

/-!
# If 6 | a then 9 | a^2

The question asks to show that `9 ∣ a²` given `6 ∣ a`.
Formalized here: for every integer `a` with `6 ∣ a`, `9 ∣ a ^ 2`.

Source: https://math.stackexchange.com/questions/749559
-/

namespace OMA.S_mse_749559

theorem main : ∀ a : ℤ, (6 : ℤ) ∣ a → (9 : ℤ) ∣ a ^ 2 := by
  sorry

end OMA.S_mse_749559
