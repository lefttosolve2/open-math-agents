import OMAStatements.S_mo_405249
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  refine ⟨?_, ?_, by ring, by ring⟩
  · have h := ((((hasDerivAt_id t).const_mul c).const_sub x).pow 2).congr_deriv
      (show _ = -2 * c * (x - c * t) by simp only [id]; norm_num; ring)
    exact h
  · have h := (((hasDerivAt_id x).sub_const (c * t)).pow 2).congr_deriv
      (show _ = 2 * (x - c * t) by simp only [id]; norm_num)
    exact h

