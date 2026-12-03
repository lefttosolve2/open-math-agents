import OMAStatements.S_mo_322728

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace OMA.X_mo_322728

lemma density_tilt (t x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (t * x^2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x^2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma integrable_tilt {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * x^2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, density_tilt]
  exact (integrable_exp_neg_mul_sq (sub_pos.mpr ht)).const_mul _

lemma integral_tilt (t : ℝ) :
    (∫ x : ℝ, Real.exp (t * x^2) ∂gaussianReal 0 1) =
      Real.sqrt (Real.pi / (1 / 2 - t)) / Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, density_tilt, integral_const_mul, integral_gaussian]
  ring

end OMA.X_mo_322728

open OMA.X_mo_322728

theorem OMA.solution : type_of% @OMA.S_mo_322728.main := by
  intro d δ p q _ hpq ht
  let μ := Measure.pi fun _ : Fin d => gaussianReal 0 1
  change ∀ a : (Fin d → ℝ) → ℝ, AEStronglyMeasurable a μ → _
  intro a ha h0
  let F (x : Fin d → ℝ) := Real.exp (δ * ∑ i, (x i)^2)
  let G (x : Fin d → ℝ) := ∏ i, Real.exp ((p * δ) * (x i)^2)
  have hF (x : Fin d → ℝ) : 0 ≤ F x := (Real.exp_pos _).le
  have hFp (x : Fin d → ℝ) : F x ^ p = G x := by
    dsimp only [F, G]
    rw [← Real.exp_mul, ← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    ring
  have hGi : Integrable G μ := Integrable.fintype_prod fun _ => integrable_tilt ht
  have hFp_int : Integrable (fun x => F x ^ p) μ := by simp_rw [hFp]; exact hGi
  have hFm : Measurable F := by unfold F; fun_prop
  have hF_Lp : MemLp F (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hFm.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hpq.nonneg, Real.norm_of_nonneg (hF _)] using hFp_int
  have ha_Lp : MemLp a (ENNReal.ofReal q) μ := by
    apply MemLp.of_bound ha 1
    exact h0.mono fun x hx => by rw [Real.norm_of_nonneg hx.1]; exact hx.2
  have hqa (x : Fin d → ℝ) (hx : a x ∈ Set.Icc (0 : ℝ) 1) : a x ^ q ≤ a x :=
    Real.rpow_le_self_of_le_one hx.1 hx.2 hpq.symm.lt.le
  have haq_int : Integrable (fun x => a x ^ q) μ := by
    apply (ha_Lp.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos)
      ENNReal.ofReal_ne_top).congr
    refine h0.mono fun x hx => ?_
    rw [ENNReal.toReal_ofReal hpq.symm.nonneg]
    change ‖a x‖ ^ q = a x ^ q
    rw [Real.norm_of_nonneg hx.1]
  have ha_int : Integrable a μ := (MemLp.of_bound (p := 1) ha 1
    (h0.mono fun x hx => by rw [Real.norm_of_nonneg hx.1]; exact hx.2)).integrable le_rfl
  have hI : (∫ x, F x ^ p ∂μ) =
      (Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi)) ^ d := by
    simp_rw [hFp]
    unfold G μ
    rw [integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp ((p * δ) * x^2)),
      Fintype.card_fin, integral_tilt]
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ hF)
    (h0.mono fun _ hx => hx.1) hF_Lp ha_Lp
  rw [hI] at hH
  apply hH.trans
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (one_div_nonneg.mpr hpq.symm.nonneg)) (by positivity)
  · exact integral_nonneg_of_ae (h0.mono fun x hx => Real.rpow_nonneg hx.1 _)
  · exact integral_mono_ae haq_int ha_int (h0.mono hqa)
