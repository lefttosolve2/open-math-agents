import OMAReductions.R_mo_453889_R1
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic


namespace OMA.MO453889

open Filter MeasureTheory Set
open scoped Topology

private theorem kernel_lower {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    (hi : IntegrableOn f (Ioi 0)) (hn : ∀ y > 0, 0 ≤ f y)
    {a b x d c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 < x) (hcd : 0 ≤ c)
    (hf : ∀ y ∈ Ioo a b, c ≤ f y) (hd : ∀ y ∈ Ioo a b, x^2 + y^2 ≤ d) :
    (b - a) * (c / d) ≤ ∫ y in Ioi 0, f y / (x^2 + y^2) := by
  let g : ℝ → ℝ := fun y => f y / (x^2 + y^2)
  have hx2 : 0 < x^2 := by positivity
  have hdpos (y : ℝ) : 0 < x^2 + y^2 := by linarith [sq_nonneg y]
  have hg : IntegrableOn g (Ioi 0) := by
    have hgcont : ContinuousOn g (Ioi 0) := hc.div (by fun_prop) fun y _ => (hdpos y).ne'
    apply (hi.norm.const_mul (x^2)⁻¹).mono' (hgcont.aestronglyMeasurable measurableSet_Ioi)
    exact ae_of_all _ fun y => by
      simp only [g, Real.norm_eq_abs, abs_div, abs_of_pos (hdpos y)]
      rw [mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hx2 (by linarith [sq_nonneg y])
  have hsub : Ioo a b ⊆ Ioi 0 := fun _ h => ha.trans_lt h.1
  have hg0 : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact div_nonneg (hn y hy) (hdpos y).le
  calc
    _ = ∫ _ in Ioo a b, c / d := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul]
    _ ≤ ∫ y in Ioo a b, g y := by
      refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        (hg.mono_set hsub) measurableSet_Ioo ?_
      intro y hy
      exact (div_le_div_of_nonneg_left hcd (hdpos y) (hd y hy)).trans
        (div_le_div_of_nonneg_right (hf y hy) (hdpos y).le)
    _ ≤ ∫ y in Ioi 0, g y := setIntegral_mono_set hg hg0 (ae_of_all _ fun _ hy => hsub hy)

private theorem not_nonnegative {f : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hc : ContinuousOn f (Ioi 0)) (hi : IntegrableOn f (Ioi 0))
    (hne : ∃ u > 0, f u ≠ 0)
    (he : ∀ x > 0, lam * f x =
      (2 * Real.pi)⁻¹ * ∫ y in Ioi (0 : ℝ), f y / (x ^ 2 + y ^ 2)) :
    ¬ (∀ y > 0, 0 ≤ f y) := by
  intro hn
  obtain ⟨u, hu, hfu⟩ := hne
  have hfpos : 0 < f u := lt_of_le_of_ne (hn u hu) hfu.symm
  have hcu := hc.continuousAt (isOpen_Ioi.mem_nhds hu)
  have hnhds : {y : ℝ | f u / 2 < f y} ∈ 𝓝 u :=
    ContinuousAt.eventually_lt continuousAt_const hcu (by linarith)
  obtain ⟨a, b, hau, hlow⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  let left := max a 0
  have hleft : left < u := max_lt hau.1 hu
  have hright : u < b := hau.2
  have hsub : Ioo left b ⊆ Ioo a b := Ioo_subset_Ioo_left (le_max_left _ _)
  let k := (2 * Real.pi)⁻¹ / lam
  have hk : 0 < k := by dsimp [k]; positivity
  have hscale (x : ℝ) (hx : 0 < x) : f x =
      k * ∫ y in Ioi (0 : ℝ), f y / (x^2+y^2) := by
    dsimp [k]
    rw [div_eq_mul_inv, mul_right_comm, ← he x hx]
    field_simp
  let c := k * ((b - left) * ((f u / 2) / (1 + b^2)))
  have hbl : left < b := hleft.trans hright
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hnear (x : ℝ) (hx : x ∈ Ioo 0 1) : c ≤ f x := by
    rw [hscale x hx.1]
    apply mul_le_mul_of_nonneg_left _ hk.le
    refine kernel_lower hc hi hn (le_max_right _ _) hbl.le hx.1 (by positivity)
      (fun y hy => (hlow (hsub hy)).le) ?_
    intro y hy
    have hypos : 0 ≤ y := (le_max_right a 0).trans hy.1.le
    have hx2 := mul_le_mul hx.2.le hx.2.le hx.1.le (by norm_num : (0 : ℝ) ≤ 1)
    have hy2 := mul_le_mul hy.2.le hy.2.le hypos (hu.trans hright).le
    nlinarith only [hx2, hy2]
  let C := k * c / 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hinv (x : ℝ) (hx : x ∈ Ioo 0 1) : C / x ≤ f x := by
    have hbound := kernel_lower hc hi hn (le_refl 0) hx.1.le hx.1 hcpos.le
      (a := 0) (b := x) (d := 2*x^2)
      (fun y hy => hnear y ⟨hy.1, hy.2.trans hx.2⟩) (by
        intro y hy
        have hsq := mul_le_mul hy.2.le hy.2.le hy.1.le hx.1.le
        nlinarith only [hsq])
    calc
      C / x = k * ((x - 0) * (c / (2*x^2))) := by
        dsimp [C]
        field_simp [hx.1.ne']
        <;> ring
      _ ≤ f x := (mul_le_mul_of_nonneg_left hbound hk.le).trans_eq (hscale x hx.1).symm
  have hint : IntegrableOn (fun x : ℝ => C / x) (Ioo 0 1) := by
    apply (hi.mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0)).mono_nonneg
      ((measurable_const.div measurable_id).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact div_nonneg hC.le hx.1.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hinv x hx
  have hInv : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 1) := by
    simpa only [IntegrableOn, Real.rpow_neg_one, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ hC.ne', one_mul]
      using hint.const_mul C⁻¹
  have impossible := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hInv
  exact (lt_irrefl (-1 : ℝ)) impossible

/-- A nonzero real continuous integrable eigenfunction of this kernel takes both signs. -/
theorem eigenfunction_changes_sign {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0)) (hi : IntegrableOn f (Ioi 0))
    (hne : ∃ u > 0, f u ≠ 0)
    (he : ∀ x > 0, lam * f x =
      (2 * Real.pi)⁻¹ * ∫ y in Ioi (0 : ℝ), f y / (x ^ 2 + y ^ 2)) :
    (∃ x > 0, 0 < f x) ∧ (∃ x > 0, f x < 0) := by
  have hn := not_nonnegative hlam hc hi hne he
  have hp := not_nonnegative (f := fun x => -f x) hlam hc.neg hi.neg
    (by simpa only [neg_ne_zero] using hne) (by
      intro x hx
      simp only [neg_div, integral_neg, mul_neg, he x hx])
  push Not at hp hn
  simpa only [neg_lt_zero] using And.intro hp hn

end OMA.MO453889


namespace OMA.MO453889

open MeasureTheory Set

private theorem kernel_scale (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (∫ y in Ioi (0 : ℝ), f (c * y) / (x ^ 2 + y ^ 2)) =
      c * ∫ y in Ioi (0 : ℝ), f y / ((c * x) ^ 2 + y ^ 2) := by
  have hrw (y : ℝ) : f (c * y) / (x ^ 2 + y ^ 2) =
      c ^ 2 * (f (c * y) / ((c * x) ^ 2 + (c * y) ^ 2)) := by
    rw [show (c * x) ^ 2 + (c * y) ^ 2 = c ^ 2 * (x ^ 2 + y ^ 2) by ring]
    rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hc.ne')]
  simp_rw [hrw, integral_const_mul]
  rw [integral_comp_mul_left_Ioi (fun y => f y / ((c * x) ^ 2 + y ^ 2)) 0 hc,
    mul_zero, smul_eq_mul, ← mul_assoc, pow_two, mul_assoc c c, mul_inv_cancel₀ hc.ne', mul_one]

end OMA.MO453889

open MeasureTheory Set in
theorem OMA.solution : OMA.R_mo_453889_R1.H2 := by
  refine ⟨?_, fun lam hlam f hcont hint hne heq =>
    OMA.MO453889.eigenfunction_changes_sign hlam hcont hint hne heq⟩
  intro c lam hc f hcont hint hne heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hcont.comp (continuous_const.mul continuous_id).continuousOn
      (fun x hx => mul_pos hc hx)
  · apply (integrableOn_Ioi_comp_mul_left_iff f 0 hc).2
    simpa only [mul_zero] using hint
  · obtain ⟨x,hx,hfx⟩ := hne
    exact ⟨x/c,div_pos hx hc,by simpa only [mul_div_cancel₀ _ hc.ne'] using hfx⟩
  · intro x hx
    rw [OMA.MO453889.kernel_scale f hc x, mul_assoc, heq _ (mul_pos hc hx)]
    ring
