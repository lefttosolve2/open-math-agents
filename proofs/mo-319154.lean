import OMAStatements.S_mo_319154
import Mathlib

open OMA.S_mo_319154


theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  have hk : 0 < C*A + 1 := by positivity
  have htpos : 0 < B / (C*A+1) := div_pos hB hk
  refine ⟨Real.sqrt (B / (C*A+1)), Real.sqrt_pos.mpr htpos, ?_⟩
  have h2 : Real.sqrt (B / (C*A+1)) ^ 2 = B / (C*A+1) := Real.sq_sqrt htpos.le
  have h4 : Real.sqrt (B / (C*A+1)) ^ 4 = (B / (C*A+1))^2 := by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, h2]
  rw [h4, h2]
  have h5 : C*A*(B / (C*A+1)) < B := by
    rw [mul_div_assoc', div_lt_iff₀ hk]; nlinarith
  nlinarith [mul_lt_mul_of_pos_left h5 htpos]
