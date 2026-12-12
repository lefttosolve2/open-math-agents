import OMAStatements.S_mse_2778826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2778826.main := by
  refine strictAnti_nat_of_succ_lt (fun n => ?_)
  show Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 2 + 4) - ((n + 1 : ℕ) : ℝ) < Real.sqrt ((n : ℝ) ^ 2 + 4) - n
  push_cast
  have ha2 : Real.sqrt ((n : ℝ) ^ 2 + 4) ^ 2 = (n : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ Real.sqrt ((n : ℝ) ^ 2 + 4) := Real.sqrt_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hna : (n : ℝ) < Real.sqrt ((n : ℝ) ^ 2 + 4) := by
    nlinarith [ha2, ha0, hn0]
  have hb : Real.sqrt (((n : ℝ) + 1) ^ 2 + 4) < Real.sqrt ((n : ℝ) ^ 2 + 4) + 1 :=
    (Real.sqrt_lt' (by positivity)).mpr (by nlinarith [ha2, hna])
  linarith
