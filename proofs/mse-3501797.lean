import OMAStatements.S_mse_3501797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3501797.main := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-Real.log 2)
  have hv : NormedSpace.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [← congrFun Real.exp_eq_exp_ℝ (-Real.log 2), Real.exp_neg, Real.exp_log two_pos]
    norm_num
  rw [hv] at h
  have hf : (fun n : ℕ => (-1 : ℝ) ^ n * Real.log 2 ^ n / (Nat.factorial n : ℝ)) = fun n : ℕ => (-Real.log 2) ^ n / (Nat.factorial n : ℝ) := by
    funext n
    rw [neg_pow (Real.log 2) n]
  rw [hf]
  exact h
