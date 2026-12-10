import OMAStatements.S_mo_130352

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_130352

noncomputable section

private def uniform : Measure ℝ := volume.restrict (Ioo 0 1)

private def positivePart (w u : ℝ) : ℝ := max 0 (w + Real.log (u / (1 - u)))

private theorem positivePart_nonneg (w u : ℝ) : 0 ≤ positivePart w u := le_max_left _ _

private theorem positivePart_measurable (w : ℝ) : Measurable (positivePart w) := by
  unfold positivePart
  fun_prop

private theorem upper_tail (w t : ℝ) (ht : 0 < t) :
    uniform {u | t < positivePart w u} = ENNReal.ofReal (1 / (Real.exp (t - w) + 1)) := by
  let e := Real.exp (t - w)
  have he : 0 < e := Real.exp_pos _
  have he₁ : 0 < e + 1 := by positivity
  have htest (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      t < positivePart w u ↔ e / (e + 1) < u := by
    have hden : 0 < 1 - u := sub_pos.mpr hu.2
    unfold positivePart
    rw [lt_max_iff, or_iff_right (not_lt_of_ge ht.le)]
    calc
      t < w + Real.log (u / (1 - u)) ↔ t - w < Real.log (u / (1 - u)) := by
        rw [sub_lt_iff_lt_add']
      _ ↔ e < u / (1 - u) := Real.lt_log_iff_exp_lt (div_pos hu.1 hden)
      _ ↔ e / (e + 1) < u := by
        rw [lt_div_iff₀ hden, div_lt_iff₀ he₁]
        constructor <;> intro h <;> linarith
  have hset : {u | t < positivePart w u} ∩ Ioo (0 : ℝ) 1 = Ioo (e / (e + 1)) 1 := by
    ext u
    constructor
    · rintro ⟨hu, h01⟩
      exact ⟨(htest u h01).mp hu, h01.2⟩
    · intro hu
      have h01 : u ∈ Ioo (0 : ℝ) 1 := ⟨(div_pos he he₁).trans hu.1, hu.2⟩
      exact ⟨(htest u h01).mpr hu.1, h01⟩
  unfold uniform
  rw [Measure.restrict_apply (measurableSet_lt measurable_const (positivePart_measurable w)),
    hset, Real.volume_Ioo]
  change ENNReal.ofReal (1 - e / (e + 1)) = ENNReal.ofReal (1 / (e + 1))
  congr 1
  field_simp
  ring

private def integrand (p w t : ℝ) : ℝ := t ^ (p - 1) / (Real.exp (t - w) + 1)

private theorem integrand_nonneg (p w : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ integrand p w t := by
  unfold integrand
  positivity

private theorem integrand_ae_nonneg (p w : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ integrand p w t := by
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
  exact integrand_nonneg p w ht.le

private theorem integrand_integrable {p : ℝ} (hp : 0 < p) (w : ℝ) :
    IntegrableOn (integrand p w) (Ioi 0) := by
  have hbound := (Real.GammaIntegral_convergent hp).const_mul (Real.exp w)
  have hnum : Measurable (fun t : ℝ => t ^ (p - 1)) := measurable_id.pow measurable_const
  have hden : Measurable (fun t : ℝ => Real.exp (t - w) + 1) := by fun_prop
  have hmeas : Measurable (integrand p w) := hnum.div hden
  apply hbound.mono' hmeas.aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
  rw [Real.norm_of_nonneg (integrand_nonneg p w ht.le)]
  calc
    integrand p w t ≤ t ^ (p - 1) / Real.exp (t - w) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg ht.le _) (Real.exp_pos _) (by linarith)
    _ = Real.exp w * (Real.exp (-t) * t ^ (p - 1)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_sub, sub_eq_add_neg w t, Real.exp_add]
      ring

private theorem moment_lintegral {p : ℝ} (hp : 0 < p) (w : ℝ) :
    (∫⁻ u, ENNReal.ofReal (positivePart w u ^ p) ∂uniform) =
      ENNReal.ofReal p * ∫⁻ t in Ioi 0, ENNReal.ofReal (integrand p w t) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul uniform
    (ae_of_all _ (positivePart_nonneg w)) (positivePart_measurable w).aemeasurable hp]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
  rw [upper_tail w t ht, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (Real.exp (t - w) + 1))]
  congr 1
  unfold integrand
  ring

private theorem moment_integrable {p : ℝ} (hp : 0 < p) (w : ℝ) :
    Integrable (fun u => positivePart w u ^ p) uniform := by
  constructor
  · have h : Measurable (fun u => positivePart w u ^ p) := (positivePart_measurable w).pow measurable_const
    exact h.aestronglyMeasurable
  · change (∫⁻ u, ‖positivePart w u ^ p‖ₑ ∂uniform) < ∞
    simp_rw [Real.enorm_of_nonneg (Real.rpow_nonneg (positivePart_nonneg w _) p)]
    rw [moment_lintegral hp w]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integrand_integrable hp w).lintegral_lt_top

private theorem moment_integral {p : ℝ} (hp : 0 < p) (w : ℝ) :
    (∫ u, positivePart w u ^ p ∂uniform) = p * ∫ t in Ioi 0, integrand p w t := by
  have h := congrArg ENNReal.toReal (moment_lintegral hp w)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le] at h
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun u => Real.rpow_nonneg (positivePart_nonneg w u) p)
      (moment_integrable hp w).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (integrand_ae_nonneg p w)
      (integrand_integrable hp w).aestronglyMeasurable]
  exact h

private theorem positivePart_memLp {p : ℝ} (hp : 0 < p) (w : ℝ) :
    MemLp (positivePart w) (ENNReal.ofReal p) uniform := by
  apply (integrable_norm_rpow_iff (positivePart_measurable w).aestronglyMeasurable
    (by positivity : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (positivePart_nonneg w _)]
    using moment_integrable hp w

private theorem norm_formula {p : ℝ} (hp : 0 < p) (w : ℝ) :
    lpNorm (positivePart w) (ENNReal.ofReal p) uniform =
      (p * Real.Gamma p) ^ (1 / p) * (negPolylogExp p w) ^ (1 / p) := by
  have hΓ := Real.Gamma_pos_of_pos hp
  have hnonneg : 0 ≤ ∫ t in Ioi 0, integrand p w t :=
    integral_nonneg_of_ae (integrand_ae_nonneg p w)
  have hfun : negPolylogExp p w = (∫ t in Ioi 0, integrand p w t) / Real.Gamma p := rfl
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity : ENNReal.ofReal p ≠ 0)
    ENNReal.ofReal_ne_top (positivePart_measurable w).aestronglyMeasurable]
  simp_rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (positivePart_nonneg w _)]
  rw [moment_integral hp w, hfun, ← Real.mul_rpow (mul_nonneg hp.le hΓ.le) (div_nonneg hnonneg hΓ.le)]
  congr 1
  · field_simp
  · simp [one_div]

private theorem norm_convex {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun w => lpNorm (positivePart w) (ENNReal.ofReal p) uniform) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hp₀ : 0 < p := by linarith
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hx' := (positivePart_memLp hp₀ x).const_smul a
  have hy' := (positivePart_memLp hp₀ y).const_smul b
  have hpt (u : ℝ) :
      ‖positivePart (a • x + b • y) u‖ ≤ (a • positivePart x + b • positivePart y) u := by
    rw [Real.norm_of_nonneg (positivePart_nonneg _ _)]
    simp only [positivePart, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    apply max_le
    · positivity
    · have hx₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (x + Real.log (u / (1 - u)))) ha
      have hy₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (y + Real.log (u / (1 - u)))) hb
      linear_combination - Real.log (u / (1 - u)) * hab + hx₁ + hy₁
  have hmono := lpNorm_mono_real (hx'.add hy') hpt
  have hadd := lpNorm_add_le hx' (g := b • positivePart y) hp'
  refine hmono.trans (hadd.trans_eq ?_)
  rw [lpNorm_const_smul, lpNorm_const_smul]
  simp [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, smul_eq_mul]

end

end OMA.S_mo_130352

open OMA.S_mo_130352 in
theorem OMA.solution : type_of% @OMA.S_mo_130352.main := by
  intro p hp
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hp₀ : 0 < p := by linarith
  have hc : 0 < (p * Real.Gamma p) ^ (1 / p) :=
    Real.rpow_pos_of_pos (mul_pos hp₀ (Real.Gamma_pos_of_pos hp₀)) _
  have h := (norm_convex hp).2 hx hy ha hb hab
  simp only [norm_formula hp₀, smul_eq_mul] at h ⊢
  apply le_of_mul_le_mul_left _ hc
  linear_combination h
