import OMAStatements.S_mo_46692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_46692.main := by
  intro x y
  have h₁ (z : ℝ) : HasDerivAt (fun t : ℝ => (t^2+y^2)/2) z z := by
    convert (((hasDerivAt_id z).pow 2).add_const (y^2)).div_const 2 using 1 <;> try rfl
    all_goals simp only [id_eq]; norm_num
  have h₂ (z : ℝ) : HasDerivAt (fun t : ℝ => (x^2+t^2)/2) z z := by
    convert (((hasDerivAt_id z).pow 2).const_add (x^2)).div_const 2 using 1 <;> try rfl
    all_goals simp only [id_eq]; norm_num
  have h₃ : (fun z : ℝ => deriv (fun t : ℝ => (t^2+y^2)/2) z) = id := by
    funext z; exact (h₁ z).deriv
  have h₄ : (fun z : ℝ => deriv (fun t : ℝ => (x^2+t^2)/2) z) = id := by
    funext z; exact (h₂ z).deriv
  refine ⟨(h₁ x).deriv, (h₂ y).deriv, ?_, ?_⟩
  · rw [h₃]; exact (hasDerivAt_id x).deriv
  · rw [h₄]; exact (hasDerivAt_id y).deriv