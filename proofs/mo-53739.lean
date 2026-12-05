import OMAStatements.S_mo_53739
import Mathlib

open OMA.S_mo_53739 in
theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  refine ⟨fun x hx => ?_, by norm_num, by norm_num, by norm_num⟩
  have hxc : x + c ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y : ℝ => y + c) 1 x := (hasDerivAt_id x).add_const c
  refine ⟨?_, ?_⟩
  · have := h1.inv hxc
    exact this.congr_deriv (by ring)
  · have h2 : HasDerivAt (fun y : ℝ => (y+c)^2) (2*(x+c)) x := by
      have := h1.pow 2
      exact this.congr_deriv (by push_cast; ring)
    have := (h2.inv (pow_ne_zero 2 hxc)).neg
    exact this.congr_deriv (by first | (field_simp; ring1) | field_simp)
