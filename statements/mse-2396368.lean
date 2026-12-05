import Mathlib

/-!
# If a² ∣ x and b² ∣ x then ab ∣ x

The question asks whether one can prove that `a² ∣ x` and `b² ∣ x` imply `ab ∣ x` without using prime factorization.
Formalized here for natural numbers.

Source: https://math.stackexchange.com/questions/2396368
-/

namespace OMA.S_mse_2396368

theorem main : ∀ a b x : ℕ, a ^ 2 ∣ x → b ^ 2 ∣ x → a * b ∣ x := by
  sorry

end OMA.S_mse_2396368
