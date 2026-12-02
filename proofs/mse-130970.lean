import OMAStatements.S_mse_130970
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_130970.main := by
  intro f g hf hg h
  have hd : Differentiable ℝ (f - g) := hf.sub hg
  have h0 : ∀ x, deriv (f - g) x = 0 := by
    intro x
    have := deriv_sub (hf x) (hg x)
    simp only [Pi.sub_def] at this ⊢
    rw [this, h x, sub_self]
  refine ⟨f 0 - g 0, fun x => ?_⟩
  have h1 := is_const_of_deriv_eq_zero hd h0 x 0
  simp only [Pi.sub_apply] at h1
  linarith
