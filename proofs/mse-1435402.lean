import OMAStatements.S_mse_1435402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1435402.main := by
  intro a h0 hs
  have h2 : ∀ n, 2 < a n := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ n ih =>
      rw [hs, Real.lt_sqrt (by norm_num)]
      nlinarith [ih]
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [hs, Real.sqrt_lt' (by linarith [h2 n])]
  nlinarith [h2 n]
