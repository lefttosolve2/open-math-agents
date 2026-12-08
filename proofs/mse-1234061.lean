import OMAStatements.S_mse_1234061
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1234061.main := by
  refine ⟨fun x => 2 * x + |x|, by fun_prop, ?_, ?_⟩
  · intro x y hxy
    have h : 2 * x + |x| = 2 * y + |y| := hxy
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
      linarith
    · rw [abs_of_nonneg hx, abs_of_nonpos hy] at h
      linarith
    · rw [abs_of_nonpos hx, abs_of_nonneg hy] at h
      linarith
    · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
      linarith
  · intro hd
    apply not_differentiableAt_abs_zero
    have h1 : DifferentiableAt ℝ (fun x : ℝ => (2 * x + |x|) - 2 * x) 0 :=
      (hd 0).sub (by fun_prop)
    simpa using h1
