import OMAStatements.S_mo_53739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro x hx
  have hpos : 0 < x + c := by linarith
  have hne : x + c ≠ 0 := hpos.ne'
  have h0 : HasDerivAt (fun y : ℝ => y + c) 1 x := (hasDerivAt_id' x).add_const c
  constructor
  · have h : HasDerivAt (fun y : ℝ => (y + c)⁻¹) (-1 / (x + c) ^ 2) x := h0.fun_inv hne
    refine h.congr_deriv ?_
    field_simp
  · have h2 : HasDerivAt (fun y : ℝ => (y + c) ^ 2) (((2 : ℕ) : ℝ) * (x + c) ^ (2 - 1) * 1) x :=
      h0.fun_pow 2
    have h3 : HasDerivAt (fun y : ℝ => ((y + c) ^ 2)⁻¹)
        (-(((2 : ℕ) : ℝ) * (x + c) ^ (2 - 1) * 1) / ((x + c) ^ 2) ^ 2) x :=
      h2.fun_inv (pow_ne_zero 2 hne)
    have h : HasDerivAt (fun y : ℝ => -((y + c) ^ 2)⁻¹)
        (-(-(((2 : ℕ) : ℝ) * (x + c) ^ (2 - 1) * 1) / ((x + c) ^ 2) ^ 2)) x := h3.fun_neg
    refine h.congr_deriv ?_
    norm_num
    field_simp
