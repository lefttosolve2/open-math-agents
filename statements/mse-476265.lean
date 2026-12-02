import Mathlib

/-!
# If 0 < c < 1 then 0 < c^2 < c < 1

The question asks for a proof that `0 < c < 1` implies `0 < c^2 < c < 1`.
Formalized here: for a real `c` with `0 < c` and `c < 1`, `0 < c ^ 2 ∧ c ^ 2 < c ∧ c < 1`.

Source: https://math.stackexchange.com/questions/476265
-/

namespace OMA.S_mse_476265

theorem main : ∀ c : ℝ, 0 < c → c < 1 → 0 < c ^ 2 ∧ c ^ 2 < c ∧ c < 1 := by
  sorry

end OMA.S_mse_476265
