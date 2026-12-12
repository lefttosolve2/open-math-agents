import Mathlib

/-!
# Three-digit numbers with digit sum 21

The question asks how many `3`-digit numbers have a digit sum of `21`. The count is `28`.

Source: https://math.stackexchange.com/questions/3808952
-/

namespace OMA.S_mse_3808952

theorem main : ((Finset.Icc 100 999).filter (fun n => n / 100 + n / 10 % 10 + n % 10 = 21)).card = 28 := by
  sorry

end OMA.S_mse_3808952
