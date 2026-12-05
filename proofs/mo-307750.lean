import OMAStatements.S_mo_307750
import Mathlib

private lemma linear_deriv (y x : ℝ) : HasDerivAt (fun z : ℝ => z + y - 1) 1 x := by
  simpa using (((hasDerivAt_id x).add_const y).sub_const (1 : ℝ))

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := by
  intro y
  refine ⟨by ring, ?_, by simp⟩
  have h : deriv (fun z : ℝ => (z + y - 1)^2) = fun x => 2 * (x + y - 1) := by
    funext x
    simpa using ((linear_deriv y x).pow 2).deriv
  rw [h]
  simpa using ((linear_deriv y (1-y)).const_mul (2 : ℝ)).deriv
