import OMAStatements.S_mo_364992
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d^2/4 := by nlinarith
  have hs : Real.sqrt (1-d^2/4) ^ 2 = 1 - d^2/4 := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.mpr hpos, ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hx, hy⟩ => ?_⟩⟩
  · have hx : x = d/2 := by
      have : d * (2*x - d) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    refine ⟨hx, ?_⟩
    have : (y - Real.sqrt (1-d^2/4)) * (y + Real.sqrt (1-d^2/4)) = 0 := by
      rw [hx] at h1
      linear_combination h1 - hs
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · have hy2 : y^2 = 1 - d^2/4 := by
      rcases hy with rfl | rfl
      · exact hs
      · rw [neg_sq]; exact hs
    subst hx
    constructor <;> linear_combination hy2
