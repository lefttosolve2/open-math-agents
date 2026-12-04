import OMAStatements.S_mo_46692
import Mathlib

theorem OMA.aux_left_46692 (c z : ℝ) : HasDerivAt (fun t : ℝ => (t^2 + c)/2) z z := by
  have h := ((hasDerivAt_pow 2 z).add_const c).div_const 2
  refine h.congr_deriv ?_
  simp

theorem OMA.aux_right_46692 (c z : ℝ) : HasDerivAt (fun t : ℝ => (c + t^2)/2) z z := by
  have h := ((hasDerivAt_pow 2 z).const_add c).div_const 2
  refine h.congr_deriv ?_
  simp

theorem OMA.solution : type_of% @OMA.S_mo_46692.main := by
  intro x y
  have h1 : (fun z : ℝ => deriv (fun t : ℝ => (t^2+y^2)/2) z) = fun z => z := by
    funext z
    exact (OMA.aux_left_46692 _ z).deriv
  have h2 : (fun z : ℝ => deriv (fun t : ℝ => (x^2+t^2)/2) z) = fun z => z := by
    funext z
    exact (OMA.aux_right_46692 _ z).deriv
  refine ⟨(OMA.aux_left_46692 _ x).deriv, (OMA.aux_right_46692 _ y).deriv, ?_, ?_⟩
  · rw [h1]
    exact (hasDerivAt_id' x).deriv
  · rw [h2]
    exact (hasDerivAt_id' y).deriv
