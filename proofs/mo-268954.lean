import OMAStatements.S_mo_268954
import Mathlib

open OMA.S_mo_268954 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_268954.main := by
  intro m hm D hD _ P hP φ hφ
  have hc : ContinuousOn φ D := (hφ 0).continuousOn
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hD P hP
  have hsub : Metric.closedBall P (δ / 2) ⊆ D := fun x hx => hball (by
    rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith)
  obtain ⟨K, hK⟩ := (isCompact_closedBall P (δ / 2)).exists_bound_of_continuousOn (hc.mono hsub)
  have hQ : ∀ r : ℝ, 0 ≤ r → r ≤ δ / 2 → ‖Q φ P r‖ ≤
      |1 / omega m| * (K * ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere).real Set.univ) := by
    intro r hr0 hr1
    unfold Q
    rw [norm_mul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply MeasureTheory.norm_integral_le_of_norm_le_const
    refine Filter.Eventually.of_forall (fun β => hK _ ?_)
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hr0, norm_eq_of_mem_sphere β, mul_one]
    exact hr1
  have hs : 0 < ((m : ℝ) - 3) / 2 + 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set s := ((m : ℝ) - 3) / 2 with hsdef
  have hs1 : s + 1 ≠ 0 := hs.ne'
  have hint : ∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable (fun r : ℝ => (t ^ 2 - r ^ 2) ^ s * r) volume 0 t := by
    intro t ht
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    apply intervalIntegral.integrableOn_deriv_of_nonneg (g := fun r => -((t ^ 2 - r ^ 2) ^ (s + 1)) / (2 * (s + 1)))
    · apply Continuous.continuousOn
      exact ((Real.continuous_rpow_const hs.le).comp
        (continuous_const.sub (continuous_pow 2))).neg.div_const _
    · intro x hx
      have hpos : 0 < t ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h1 : HasDerivAt (fun r : ℝ => t ^ 2 - r ^ 2) (-(2 * x)) x := by
        exact ((hasDerivAt_pow 2 x).const_sub (t ^ 2)).congr_deriv (by norm_num)
      have h2 := h1.rpow_const (p := s + 1) (Or.inl hpos.ne')
      have h3 : HasDerivAt (fun r : ℝ => -((t ^ 2 - r ^ 2) ^ (s + 1)))
          (-(-(2 * x) * (s + 1) * (t ^ 2 - x ^ 2) ^ (s + 1 - 1))) x := h2.neg
      have h4 := h3.div_const (2 * (s + 1))
      have e : (t ^ 2 - x ^ 2) ^ s * x =
          -(-(2 * x) * (s + 1) * (t ^ 2 - x ^ 2) ^ (s + 1 - 1)) / (2 * (s + 1)) := by
        rw [add_sub_cancel_right]
        field_simp
      rw [e]
      exact h4
    · intro x hx
      have hpos : 0 ≤ t ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      exact mul_nonneg (Real.rpow_nonneg hpos _) hx.1.le
  refine Asymptotics.IsBigO.of_bound ((1 / ((m - 2).factorial : ℝ)) *
    (|1 / omega m| * (K * ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere).real Set.univ))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with t ht
  have hw := hint t ht.1.le
  have hnn : 0 ≤ ∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ s * r :=
    intervalIntegral.integral_nonneg ht.1.le
      (fun u hu => mul_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _) hu.1)
  rw [Real.norm_of_nonneg hnn]
  unfold v
  rw [norm_mul]
  have hfac : ‖(1 / ((m - 2).factorial : ℝ))‖ = 1 / ((m - 2).factorial : ℝ) :=
    Real.norm_of_nonneg (by positivity)
  rw [hfac, mul_assoc (1 / ((m - 2).factorial : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ s * r * Q φ P r‖
      ≤ ∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ s * r *
          (|1 / omega m| * (K * ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere).real
            Set.univ)) := by
        apply intervalIntegral.norm_integral_le_of_norm_le ht.1.le
        · refine Filter.Eventually.of_forall (fun r hr => ?_)
          have hwr : 0 ≤ (t ^ 2 - r ^ 2) ^ s * r :=
            mul_nonneg (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _) hr.1.le
          rw [norm_mul, Real.norm_of_nonneg hwr]
          exact mul_le_mul_of_nonneg_left (hQ r hr.1.le (by linarith [hr.2, ht.2])) hwr
        · exact hw.mul_const _
    _ = _ := by rw [intervalIntegral.integral_mul_const, mul_comm]
