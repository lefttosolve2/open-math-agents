import OMAStatements.S_mo_46692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_46692.main := by
  intro x y
  have h1 : ∀ c : ℝ, deriv (fun t : ℝ => (t^2+c^2)/2) = fun t => t := by
    intro c
    funext t
    have : HasDerivAt (fun t : ℝ => (t^2+c^2)/2) t t :=
      (((hasDerivAt_pow 2 t).add_const (c^2)).div_const 2).congr_deriv (by norm_num)
    exact this.deriv
  have h2 : ∀ c : ℝ, deriv (fun t : ℝ => (c^2+t^2)/2) = fun t => t := by
    intro c
    funext t
    have : HasDerivAt (fun t : ℝ => (c^2+t^2)/2) t t :=
      (((hasDerivAt_pow 2 t).const_add (c^2)).div_const 2).congr_deriv (by norm_num)
    exact this.deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
  · rw [h2]
  · rw [h1]; simp
  · rw [h2]; simp
