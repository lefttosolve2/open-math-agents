import Mathlib

/-!
# Numbers from 1 to 250 not divisible by 2, 3, 5 or 7

The question asks how many numbers between `1` and `250` are not divisible by `2, 3, 5` or `7`.
Formalized here: the number of `n ∈ [1, 250]` with none of `2, 3, 5, 7` dividing `n` is `57`.

Source: https://math.stackexchange.com/questions/2309178
-/

namespace OMA.S_mse_2309178

theorem main : ((Finset.Icc 1 250).filter (fun n : ℕ => ¬ 2 ∣ n ∧ ¬ 3 ∣ n ∧ ¬ 5 ∣ n ∧ ¬ 7 ∣ n)).card = 57 := by
  sorry

end OMA.S_mse_2309178
