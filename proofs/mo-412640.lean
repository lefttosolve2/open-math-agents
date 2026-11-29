import OMAStatements.S_mo_412640
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  have h : ∫ y : ℝ in (0 : ℝ)..L, Real.sin (x + y) = Real.cos x - Real.cos (x + L) := by
    rw [intervalIntegral.integral_comp_add_left (fun t => Real.sin t) x, integral_sin, add_zero]
  rw [h, abs_div, abs_of_pos hL]
  have h1 := Real.cos_le_one x
  have h2 := Real.neg_one_le_cos x
  have h3 := Real.cos_le_one (x + L)
  have h4 := Real.neg_one_le_cos (x + L)
  have h5 : |Real.cos x - Real.cos (x + L)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  gcongr
