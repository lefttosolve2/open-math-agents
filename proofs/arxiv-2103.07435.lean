import OMAStatements.S_arxiv_2103_07435
import Mathlib

/-!
Expand the squared distance from P j f to a e (with a = inner e f) as
inner f (P*P f) - 2 a inner e (P*P f) + a^2 using the adjoint and P j e = e.
Weak convergence of P*P gives the limit a^2 - 2 a^2 + a^2 = 0; take square roots.
-/

open Filter Topology InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07435.main := by
  intro H _ _ _ e he P hP hweak f
  set a := ⟪e, f⟫_ℝ with ha
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have key : ∀ j, ‖P j f - a • e‖ ^ 2 =
      ⟪f, (P j).adjoint (P j f)⟫_ℝ - 2 * a * ⟪e, (P j).adjoint (P j f)⟫_ℝ + a ^ 2 := by
    intro j
    rw [norm_sub_sq_real, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, hP, real_inner_self_eq_norm_sq, inner_smul_right,
      norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    linear_combination (-2 * a) * real_inner_comm e (P j f)
  have h1 := hweak f f
  have h2 := hweak e f
  rw [← ha, inner_smul_right, ← real_inner_comm f e, ← ha] at h1
  rw [← ha, inner_smul_right, real_inner_self_eq_norm_sq, he] at h2
  have h3 : Tendsto (fun j => ‖P j f - a • e‖ ^ 2) atTop (𝓝 0) := by
    have := (h1.sub (h2.const_mul (2 * a))).add_const (a ^ 2)
    rw [show a * a - 2 * a * (a * 1 ^ 2) + a ^ 2 = 0 by ring] at this
    exact this.congr (fun j => (key j).symm)
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h3.sqrt
