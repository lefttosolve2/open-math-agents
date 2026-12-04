import OMAStatements.S_mo_270683
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_270683.main := by
  intro a ha
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have h : a * x < a * y := mul_lt_mul_of_pos_left hxy (by linarith)
    show a * x - 1 < a * y - 1
    linarith
  · intro x hx
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · linarith
    · have hs := Real.sqrt_nonneg x
      linarith
  · have h : Filter.Tendsto (fun x : ℝ => a - x⁻¹) Filter.atTop (nhds (a - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with x hx
    rw [sub_div, mul_div_assoc, div_self hx, mul_one, one_div]
