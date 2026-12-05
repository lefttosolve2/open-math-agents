import Mathlib

/-!
# Nine workers assemble 25 parts in 5 hours

The question asks how many computer parts `9` workers assemble in `5` hours if `3` workers assemble `5` parts in `3` hours.
Formalized here: `(9 · 5 · 5) / (3 · 3) = 25`.

Source: https://math.stackexchange.com/questions/2043463
-/

namespace OMA.S_mse_2043463

theorem main : (9 * 5 * 5 : ℚ) / (3 * 3) = 25 := by
  sorry

end OMA.S_mse_2043463
