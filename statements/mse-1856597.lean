import Mathlib

/-!
# If a² divides a then a is -1, 0 or 1

The question asks for a proof that if `a²` divides `a`, then `a ∈ {-1, 0, 1}`.
Formalized here: for an integer `a`, `a ^ 2 ∣ a` implies `a = -1 ∨ a = 0 ∨ a = 1`.

Source: https://math.stackexchange.com/questions/1856597
-/

namespace OMA.S_mse_1856597

theorem main : ∀ a : ℤ, a ^ 2 ∣ a → a = -1 ∨ a = 0 ∨ a = 1 := by
  sorry

end OMA.S_mse_1856597
