import OMAStatements.S_mo_247468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ0 hμ1
  constructor
  · rw [div_mul_cancel₀ _ hs.ne', show (1 - μ - 1) = -μ by ring, abs_neg, abs_of_nonneg hμ0]
  · intro w hw
    have h1 := (abs_le.mp hw).1
    rw [abs_of_nonneg (div_nonneg (by linarith) hs.le), div_le_iff₀ hs]
    have h2 : w * s ≤ |w| * s := mul_le_mul_of_nonneg_right (le_abs_self w) hs.le
    linarith
