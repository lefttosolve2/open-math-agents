import OMAStatements.S_mo_35928
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_35928.main := by
  intro x y hx hy
  have h : 0 < x + y := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ h (by norm_num)]
    nlinarith [sq_nonneg (x-y)]
  · rw [div_eq_div_iff h.ne' (by norm_num)]
    constructor
    · intro e
      have : (x-y)^2 = 0 := by nlinarith
      have := pow_eq_zero_iff (n:=2) (by norm_num) |>.mp this
      linarith
    · rintro rfl; ring
