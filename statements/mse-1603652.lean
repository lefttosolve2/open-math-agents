import Mathlib

/-!
# If c | a - b and c | a' - b' then c | aa' - bb'

The question asks to show that if `c ∣ a - b` and `c ∣ a' - b'` then `c ∣ a a' - b b'`.
Formalized here: for integers `a b a' b' c`, the implication holds.

Source: https://math.stackexchange.com/questions/1603652
-/

namespace OMA.S_mse_1603652

theorem main : ∀ a b a' b' c : ℤ, c ∣ a - b → c ∣ a' - b' → c ∣ a * a' - b * b' := by
  sorry

end OMA.S_mse_1603652
