import Mathlib

/-!
# b ≤ a ≤ c implies |a| ≤ max(|b|, |c|)

The question asks for a proof that `|a| ≤ max{|b|, |c|}` if `b ≤ a ≤ c`.
Formalized here: for real `a, b, c`.

Source: https://math.stackexchange.com/questions/3918165
-/

namespace OMA.S_mse_3918165

theorem main : ∀ a b c : ℝ, b ≤ a → a ≤ c → |a| ≤ max |b| |c| := by
  sorry

end OMA.S_mse_3918165
