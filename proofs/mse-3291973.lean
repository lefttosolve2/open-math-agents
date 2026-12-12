import OMAStatements.S_mse_3291973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3291973.main := by
  first
    | exact (Real.strictMonoOn_log.add (Real.strictMono_exp.strictMonoOn _)).injOn
    | (intro x hx y hy hxy
       by_contra hne
       rcases lt_or_gt_of_ne hne with h | h
       · have h1 := Real.log_lt_log hx h
         have h2 := Real.exp_lt_exp.mpr h
         simp only at hxy
         linarith
       · have h1 := Real.log_lt_log hy h
         have h2 := Real.exp_lt_exp.mpr h
         simp only at hxy
         linarith)
