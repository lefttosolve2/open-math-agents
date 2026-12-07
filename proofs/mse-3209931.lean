import OMAStatements.S_mse_3209931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3209931.main := by
  intro f g hf hg hg0 hfg
  have hd : Differentiable ℝ (fun x => f x / g x) := hf.div hg hg0
  have hz : ∀ x, deriv (fun x => f x / g x) x = 0 := by
    intro x
    show deriv (f / g) x = 0
    rw [deriv_div (hf x) (hg x) (hg0 x), mul_comm (deriv f x), hfg x, sub_self, zero_div]
  refine ⟨f 0 / g 0, fun x => ?_⟩
  have h := is_const_of_deriv_eq_zero hd hz x 0
  rw [← h]
  exact (div_mul_cancel₀ (f x) (hg0 x)).symm
