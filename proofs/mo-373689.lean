import OMAStatements.S_mo_373689
import Mathlib

/-!
Fix `x` and let `t0` minimise `f ^ 2` on `[x - ℓ, x]`; then `ℓ * f t0 ^ 2` is at most the integral
of `f ^ 2` over one period. By the fundamental theorem of calculus and `2ab ≤ a² + b²`,
`f x ^ 2 - f t0 ^ 2` is at most the integral of `f ^ 2 + f' ^ 2` over `[x - ℓ, x]`, which equals
`I`, the integral over `[0, ℓ]` by periodicity. Hence `f x ^ 2 ≤ I / ℓ + I ≤ (ℓ / 2 + 2 / ℓ) I`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hf hp x
  have hc : Continuous f := hf.continuous
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hdc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hdp : Function.Periodic (deriv f) ℓ := fun t => by
    rw [← deriv_comp_add_const, show (fun y => f (y + ℓ)) = f from funext hp]
  have hgp : Function.Periodic (fun t => f t ^ 2 + deriv f t ^ 2) ℓ := fun t => by
    simp only [hp t, hdp t]
  have hfp : Function.Periodic (fun t => f t ^ 2) ℓ := fun t => by
    simp only [hp t]
  have hgc : Continuous (fun t => f t ^ 2 + deriv f t ^ 2) := by fun_prop
  have hfc : Continuous (fun t => f t ^ 2) := by fun_prop
  have hI := hgp.intervalIntegral_add_eq (x - ℓ) 0
  have hJ := hfp.intervalIntegral_add_eq (x - ℓ) 0
  rw [sub_add_cancel, zero_add] at hI hJ
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 (by linarith : x - ℓ ≤ x)) hfc.continuousOn
  have h1 : ℓ * f t0 ^ 2 ≤ ∫ t in (x - ℓ)..x, f t ^ 2 := by
    calc ℓ * f t0 ^ 2 = ∫ _ in (x - ℓ)..x, f t0 ^ 2 := by
          simp [intervalIntegral.integral_const]
      _ ≤ _ := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hfc.intervalIntegrable _ _) (fun y hy => isMinOn_iff.1 hmin y hy)
  have h2 : ∫ t in t0..x, 2 * f t * deriv f t = f x ^ 2 - f t0 ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => by simpa using (hd y).hasDerivAt.pow 2)
      ((by fun_prop : Continuous fun t => 2 * f t * deriv f t).intervalIntegrable _ _)
  have h3 : ∫ t in t0..x, 2 * f t * deriv f t ≤ ∫ t in t0..x, (f t ^ 2 + deriv f t ^ 2) :=
    intervalIntegral.integral_mono_on ht0.2
      ((by fun_prop : Continuous fun t => 2 * f t * deriv f t).intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _) (fun y _ => by nlinarith [sq_nonneg (f y - deriv f y)])
  have h4 : ∫ t in t0..x, (f t ^ 2 + deriv f t ^ 2) ≤
      ∫ t in (x - ℓ)..x, (f t ^ 2 + deriv f t ^ 2) :=
    intervalIntegral.integral_mono_interval ht0.1 ht0.2 le_rfl
      (Filter.Eventually.of_forall (fun y => add_nonneg (sq_nonneg (f y)) (sq_nonneg _)))
      (hgc.intervalIntegrable _ _)
  have h5 : ∫ t in (0 : ℝ)..ℓ, f t ^ 2 ≤ ∫ t in (0 : ℝ)..ℓ, (f t ^ 2 + deriv f t ^ 2) :=
    intervalIntegral.integral_mono_on hℓ.le (hfc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _) (fun y _ => le_add_of_nonneg_right (sq_nonneg _))
  have hI0 : 0 ≤ ∫ t in (0 : ℝ)..ℓ, (f t ^ 2 + deriv f t ^ 2) :=
    intervalIntegral.integral_nonneg hℓ.le (fun y _ => by positivity)
  rw [hI] at h4
  rw [hJ] at h1
  rw [show ℓ / 2 + 2 / ℓ = (ℓ ^ 2 + 4) / (2 * ℓ) by field_simp; ring, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hI0 (sq_nonneg (ℓ - 1))]
