import OMAStatements.S_mo_471803
import Mathlib

/-!
Take σ x = 1 + |x|. It is 1-Lipschitz and at least 1. If smooth m, p satisfied
m x * p x * (1 + |x|) ^ 2 = 2, then m * p never vanishes, so 2 / (m * p) = (1 + |x|) ^ 2 is
differentiable, and |x| = (2 / (m x * p x) - 1 - x ^ 2) / 2 would be differentiable at 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_471803.main := by
  refine ⟨fun x => 1 + |x|, ?_, ?_, ?_⟩
  · refine LipschitzWith.mk_one fun x y => ?_
    show dist (1 + |x|) (1 + |y|) ≤ dist x y
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub]
    exact abs_abs_sub_abs_le_abs_sub x y
  · intro x
    show 1 ≤ 1 + |x|
    exact le_add_of_nonneg_right (abs_nonneg x)
  · show ¬ ∃ m p : ℝ → ℝ, ContDiff ℝ ⊤ m ∧ ContDiff ℝ ⊤ p ∧ ∀ x, m x * p x * (1 + |x|) ^ 2 = 2
    rintro ⟨m, p, hm, hp, h⟩
    have hne : ∀ x, m x * p x ≠ 0 := by
      intro x hx
      have h2 := h x
      rw [hx, zero_mul] at h2
      norm_num at h2
    have hm' : DifferentiableAt ℝ m 0 := hm.differentiable (by simp) 0
    have hp' : DifferentiableAt ℝ p 0 := hp.differentiable (by simp) 0
    have hd : DifferentiableAt ℝ (fun x : ℝ => (2 / (m x * p x) - 1 - x ^ 2) / 2) 0 :=
      ((((differentiableAt_const _).div (hm'.mul hp') (hne 0)).sub
        (differentiableAt_const _)).sub (differentiableAt_id.pow 2)).div_const 2
    have heq : (fun x : ℝ => (2 / (m x * p x) - 1 - x ^ 2) / 2) = (abs : ℝ → ℝ) := by
      funext x
      have h1 : 2 / (m x * p x) = (1 + |x|) ^ 2 := by
        rw [div_eq_iff (hne x)]
        linear_combination -(h x)
      rw [h1, add_sq, sq_abs]
      ring
    rw [heq] at hd
    exact not_differentiableAt_abs_zero hd
