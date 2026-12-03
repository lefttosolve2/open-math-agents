import Mathlib

/-!
# The set {7a + 3b} is all of Z

The question asks to describe the set `A = {7a + 3b : a, b ∈ ℤ}` (the answer being all of `ℤ`).
Formalized here: `{x : ℤ | ∃ a b : ℤ, x = 7a + 3b} = Set.univ`.

Source: https://math.stackexchange.com/questions/3739448
-/

namespace OMA.S_mse_3739448

theorem main : {x : ℤ | ∃ a b : ℤ, x = 7 * a + 3 * b} = Set.univ := by
  sorry

end OMA.S_mse_3739448
