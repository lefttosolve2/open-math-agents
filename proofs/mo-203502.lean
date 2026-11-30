import OMAStatements.S_mo_203502
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203502.main) := by
  intro h
  have h2 := h 2 Nat.prime_two 3 1 (by norm_num) (by exact Nat.prime_three.squarefree)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlog0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hge : (6 : ℝ) < Real.pi * (2 : ℕ) / Real.log (2 : ℕ) := by
    rw [lt_div_iff₀ (by exact_mod_cast hlog0)]
    push_cast
    nlinarith
  have : (36 : ℝ) < (Real.pi * (2 : ℕ) / Real.log (2 : ℕ)) ^ 2 := by nlinarith
  norm_num at h2
  push_cast at this
  linarith
