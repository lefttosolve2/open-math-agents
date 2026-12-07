import OMAStatements.S_mo_368642

open Set Filter
open scoped Topology
noncomputable section

namespace OMA.S_mo_368642

def my_f : ℂ → ℝ := fun z => 1 + Real.sqrt (max (Complex.normSq z - 1) 0)

private lemma continuous_my_f : Continuous my_f := by
  unfold my_f
  apply Continuous.add continuous_const
  apply Real.continuous_sqrt.comp
  apply Continuous.max
  · exact Complex.continuous_normSq.sub continuous_const
  · exact continuous_const

private lemma my_f_eq_one : ∀ z ∈ Metric.sphere (0 : ℂ) 1, my_f z = 1 := by
  intro z hz
  have h : ‖z‖ = 1 := by
    have hd : dist z 0 = 1 := hz
    rwa [dist_eq_norm, sub_zero] at hd
  have hns : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, h]
    norm_num
  unfold my_f
  rw [hns]
  norm_num

private lemma normSq_exp_mul_I (θ : ℝ) : Complex.normSq (Complex.exp (θ * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
  simp

private lemma normSq_circleMap_zero (R : ℝ) (θ : ℝ) :
    Complex.normSq (circleMap 0 R θ) = R^2 := by
  simp only [circleMap, zero_add]
  rw [Complex.normSq_mul, Complex.normSq_ofReal, normSq_exp_mul_I]
  ring_nf

private lemma norm_circleMap_zero (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) :
    ‖circleMap 0 R θ‖ = R := by
  have hsq : ‖circleMap 0 R θ‖^2 = R^2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_circleMap_zero]
  have hnn : 0 ≤ ‖circleMap 0 R θ‖ := norm_nonneg _
  calc ‖circleMap 0 R θ‖ = Real.sqrt (‖circleMap 0 R θ‖^2) := (Real.sqrt_sq hnn).symm
    _ = Real.sqrt (R^2) := by rw [hsq]
    _ = R := Real.sqrt_sq hR

private lemma norm_deriv_circleMap_zero (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) :
    ‖deriv (circleMap 0 R) θ‖ = R := by
  rw [deriv_circleMap, norm_mul]
  have h1 : ‖circleMap 0 R θ‖ = R := norm_circleMap_zero R hR θ
  have h2 : ‖(Complex.I : ℂ)‖ = 1 := Complex.norm_I
  rw [h1, h2, mul_one]

private lemma integrand_const (t : ℝ) (ht : 0 < t) (θ : ℝ) :
    my_f (circleMap 0 (1+t) θ) * ‖deriv (circleMap 0 (1+t)) θ‖
    = (1 + Real.sqrt (2*t + t^2)) * (1+t) := by
  have hR : 0 ≤ 1 + t := by linarith
  have hns : Complex.normSq (circleMap 0 (1+t) θ) = (1+t)^2 := normSq_circleMap_zero (1+t) θ
  have hpos : 0 ≤ (1+t)^2 - 1 := by nlinarith
  have hmax : max ((1+t)^2 - 1) 0 = (1+t)^2 - 1 := max_eq_left hpos
  have hf : my_f (circleMap 0 (1+t) θ) = 1 + Real.sqrt (2*t + t^2) := by
    unfold my_f
    rw [hns, hmax]
    congr 1
    ring
  have hderiv : ‖deriv (circleMap 0 (1+t)) θ‖ = 1 + t := norm_deriv_circleMap_zero (1+t) hR θ
  rw [hf, hderiv]

private lemma diskBoundaryIntegral_my_f_pos (t : ℝ) (ht : 0 < t) :
    diskBoundaryIntegral my_f t = 2 * Real.pi * (1 + Real.sqrt (2*t + t^2)) * (1+t) := by
  unfold diskBoundaryIntegral
  have h : ∀ θ, my_f (circleMap 0 (1+t) θ) * ‖deriv (circleMap 0 (1+t)) θ‖
      = (1 + Real.sqrt (2*t + t^2)) * (1+t) := fun θ => integrand_const t ht θ
  have h1 : ∫ θ in (0 : ℝ)..2 * Real.pi, my_f (circleMap 0 (1+t) θ) * ‖deriv (circleMap 0 (1+t)) θ‖
      = ∫ θ in (0 : ℝ)..2 * Real.pi, (1 + Real.sqrt (2*t + t^2)) * (1+t) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact h θ
  rw [h1, intervalIntegral.integral_const]
  ring_nf

private lemma diskBoundaryIntegral_my_f_zero :
    diskBoundaryIntegral my_f 0 = 2 * Real.pi := by
  unfold diskBoundaryIntegral
  have h : ∀ θ, my_f (circleMap 0 (1+0) θ) * ‖deriv (circleMap 0 (1+0)) θ‖ = 1 := by
    intro θ
    have hns : Complex.normSq (circleMap 0 (1+0) θ) = (1+0)^2 := normSq_circleMap_zero (1+0) θ
    have hf : my_f (circleMap 0 (1+0) θ) = 1 := by
      unfold my_f
      rw [hns]
      norm_num
    have hderiv : ‖deriv (circleMap 0 (1+0)) θ‖ = 1 := by
      have hR : 0 ≤ 1 + (0:ℝ) := by norm_num
      rw [norm_deriv_circleMap_zero (1+0) hR θ]
      norm_num
    rw [hf, hderiv]
    norm_num
  have h1 : ∫ θ in (0 : ℝ)..2 * Real.pi, my_f (circleMap 0 (1+0) θ) * ‖deriv (circleMap 0 (1+0)) θ‖
      = ∫ θ in (0 : ℝ)..2 * Real.pi, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact h θ
  rw [h1, intervalIntegral.integral_const]
  ring_nf

private lemma sqrt_two_t_add_sq (t : ℝ) (ht : 0 < t) :
    Real.sqrt (2*t + t^2) = t * Real.sqrt (2/t + 1) := by
  have h : 2*t + t^2 = t^2 * (2/t + 1) := by
    field_simp [ne_of_gt ht]
  rw [h, Real.sqrt_mul (sq_nonneg t) (2/t + 1), Real.sqrt_sq (le_of_lt ht)]

private lemma quotient_eq (t : ℝ) (ht : 0 < t) :
    (diskBoundaryIntegral my_f t - diskBoundaryIntegral my_f 0) / t
    = 2 * Real.pi * (1 + (1+t) * Real.sqrt (2*t + t^2) / t) := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  rw [diskBoundaryIntegral_my_f_pos t ht, diskBoundaryIntegral_my_f_zero]
  field_simp [ht_ne]
  ring_nf

private lemma quotient_ge_lower (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    2 * Real.pi * (1 + Real.sqrt (2/t + 1)) ≤
      (diskBoundaryIntegral my_f t - diskBoundaryIntegral my_f 0) / t := by
  rw [quotient_eq t ht]
  have h_sqrt : Real.sqrt (2*t + t^2) = t * Real.sqrt (2/t + 1) := sqrt_two_t_add_sq t ht
  have h_div : (1+t) * Real.sqrt (2*t + t^2) / t = (1+t) * Real.sqrt (2/t + 1) := by
    rw [h_sqrt]
    field_simp [ne_of_gt ht]
  rw [h_div]
  have h1t : (1:ℝ) ≤ 1 + t := by linarith
  have h_sqrt_nonneg : 0 ≤ Real.sqrt (2/t + 1) := Real.sqrt_nonneg _
  have h_ineq : Real.sqrt (2/t + 1) ≤ (1+t) * Real.sqrt (2/t + 1) := by
    calc Real.sqrt (2/t + 1) = 1 * Real.sqrt (2/t + 1) := (one_mul _).symm
      _ ≤ (1+t) * Real.sqrt (2/t + 1) := mul_le_mul_of_nonneg_right h1t h_sqrt_nonneg
  have h_main : 1 + Real.sqrt (2/t + 1) ≤ 1 + (1+t) * Real.sqrt (2/t + 1) := by linarith
  exact mul_le_mul_of_nonneg_left h_main (by positivity : (0:ℝ) ≤ 2 * Real.pi)

private lemma tendsto_two_div_add_one : Tendsto (fun t : ℝ => 2/t + 1) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun t : ℝ => 2 * t⁻¹) (𝓝[>] 0) atTop := h1.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have h3 : Tendsto (fun t : ℝ => 2 * t⁻¹ + 1) (𝓝[>] 0) atTop := by
    apply tendsto_atTop_mono (fun t => ?_) h2
    linarith
  simpa [div_eq_mul_inv] using h3

private lemma tendsto_sqrt_two_div_add_one : Tendsto (fun t : ℝ => Real.sqrt (2/t + 1)) (𝓝[>] 0) atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_two_div_add_one

private lemma tendsto_lower_bound : Tendsto (fun t : ℝ => 2 * Real.pi * (1 + Real.sqrt (2/t + 1))) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun t : ℝ => 1 + Real.sqrt (2/t + 1)) (𝓝[>] 0) atTop := by
    apply tendsto_atTop_mono (fun t => ?_) tendsto_sqrt_two_div_add_one
    linarith [Real.sqrt_nonneg (2/t + 1)]
  exact h1.const_mul_atTop (by positivity : (0:ℝ) < 2 * Real.pi)

private lemma eventually_lower_bound :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 2 * Real.pi * (1 + Real.sqrt (2/t + 1)) ≤
      (diskBoundaryIntegral my_f t - diskBoundaryIntegral my_f 0) / t := by
  have hIoo : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hIoo] with t ht
  exact quotient_ge_lower t ht.1 ht.2

private lemma tendsto_quotient :
    Tendsto (fun t => (diskBoundaryIntegral my_f t - diskBoundaryIntegral my_f 0) / t)
      (𝓝[>] (0 : ℝ)) atTop := by
  rw [tendsto_atTop]
  intro a
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), a ≤ 2 * Real.pi * (1 + Real.sqrt (2 / t + 1)) :=
    tendsto_atTop.1 tendsto_lower_bound a
  filter_upwards [hb, eventually_lower_bound] with t h1 h2
  linarith

end OMA.S_mo_368642

theorem OMA.solution : type_of% @OMA.S_mo_368642.main := by
  exact ⟨OMA.S_mo_368642.my_f, OMA.S_mo_368642.continuous_my_f,
    OMA.S_mo_368642.my_f_eq_one, OMA.S_mo_368642.tendsto_quotient⟩
