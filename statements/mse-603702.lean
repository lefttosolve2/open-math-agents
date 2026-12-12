import Mathlib

/-!
# Integers between 100 and 500 divisible by 6 and 12 but not by 9

The question asks how many integers between `100` and `500` are divisible by both `6` and `12`
but not by `9`.
Formalized here: counting the integers strictly between `100` and `500`; there are `22`.

Source: https://math.stackexchange.com/questions/603702
-/

namespace OMA.S_mse_603702

theorem main : ((Finset.Ioo 100 500).filter (fun n : ℕ => 6 ∣ n ∧ 12 ∣ n ∧ ¬ 9 ∣ n)).card = 22 := by
  sorry

end OMA.S_mse_603702
