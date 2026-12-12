import OMAStatements.S_mse_2841408
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2841408.main := by
  intro f hf x
  have hb : ∀ y ∈ (Set.univ : Set ℝ), ‖deriv f y‖ ≤ 1 := by
    intro y _
    rw [(hf y).deriv, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  have hd : ∀ y ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ f y := fun y _ => (hf y).differentiableAt
  have := Convex.norm_image_sub_le_of_norm_deriv_le hd hb convex_univ (Set.mem_univ x) (Set.mem_univ (2 * x))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at this
  calc |f (2 * x) - f x| ≤ |2 * x - x| := this
    _ = |x| := by ring_nf
