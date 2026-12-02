import OMAStatements.S_mo_312334
import Mathlib

namespace OMA.P312334

open MeasureTheory
open scoped ENNReal NNReal

lemma part1 (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (J : Measure (X × X)) (hJ : OMA.S_mo_312334.IsCoupling P Q J)
    (K : ℝ≥0) (f : X × X → ℝ) (hf : LipschitzWith K f)
    (hi1 : Integrable f (P.prod Q)) (hi2 : Integrable f J) :
    ENNReal.ofReal (OMA.S_mo_312334.meanGap P Q J f) ≤
      K * OMA.S_mo_312334.W₁ (P.prod Q) J := by
  have hJuniv : J Set.univ = 1 := by
    have h := congrArg (fun m : Measure X => m Set.univ) hJ.1
    rw [Measure.map_apply measurable_fst MeasurableSet.univ] at h
    simpa using h
  have : IsProbabilityMeasure J := ⟨hJuniv⟩
  have key : ∀ π : Measure ((X × X) × (X × X)),
      OMA.S_mo_312334.IsCoupling (P.prod Q) J π →
      ENNReal.ofReal (OMA.S_mo_312334.meanGap P Q J f) ≤
        K * ∫⁻ x, edist x.1 x.2 ∂π := by
    intro π hπ
    have h1 : Integrable f (π.map Prod.fst) := by rw [hπ.1]; exact hi1
    have h2 : Integrable f (π.map Prod.snd) := by rw [hπ.2]; exact hi2
    have e1 : ∫ x, f x ∂P.prod Q = ∫ z, f z.1 ∂π := by
      rw [← hπ.1, integral_map measurable_fst.aemeasurable h1.aestronglyMeasurable]
    have e2 : ∫ x, f x ∂J = ∫ z, f z.2 ∂π := by
      rw [← hπ.2, integral_map measurable_snd.aemeasurable h2.aestronglyMeasurable]
    have g1 : Integrable (fun z : (X × X) × (X × X) => f z.1) π :=
      (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).mp h1
    have g2 : Integrable (fun z : (X × X) × (X × X) => f z.2) π :=
      (integrable_map_measure h2.aestronglyMeasurable measurable_snd.aemeasurable).mp h2
    unfold OMA.S_mo_312334.meanGap
    rw [e1, e2, ← integral_sub g1 g2, ← Real.enorm_eq_ofReal_abs]
    calc ‖∫ z, (f z.1 - f z.2) ∂π‖ₑ ≤ ∫⁻ z, ‖f z.1 - f z.2‖ₑ ∂π :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ z, (K : ℝ≥0∞) * edist z.1 z.2 ∂π := by
          apply lintegral_mono
          intro z
          show ‖f z.1 - f z.2‖ₑ ≤ _
          rw [← edist_eq_enorm_sub]
          exact hf z.1 z.2
      _ = K * ∫⁻ z, edist z.1 z.2 ∂π := lintegral_const_mul' _ _ ENNReal.coe_ne_top
  have : Nonempty {π : Measure ((X × X) × (X × X)) //
      OMA.S_mo_312334.IsCoupling (P.prod Q) J π} := by
    refine ⟨⟨(P.prod Q).prod J, ?_, ?_⟩⟩
    · rw [Measure.map_fst_prod]; simp [hJuniv]
    · rw [Measure.map_snd_prod]; simp
  unfold OMA.S_mo_312334.W₁
  rw [ENNReal.mul_iInf (by simp)]
  exact le_iInf fun π => key π.1 π.2


noncomputable def PP (t : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac t)

lemma PP_prob (t : ℝ) : IsProbabilityMeasure (PP t) := by
  constructor
  simp only [PP, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma PP_int (t : ℝ) (g : ℝ → ℝ) : Integrable g (PP t) := by
  unfold PP
  refine Integrable.smul_measure ?_ (by norm_num)
  exact (integrable_dirac enorm_lt_top).add_measure (integrable_dirac enorm_lt_top)

lemma PP_integral (t : ℝ) (g : ℝ → ℝ) : ∫ x, g x ∂(PP t) = (g 0 + g t) / 2 := by
  unfold PP
  rw [integral_smul_measure, integral_add_measure (integrable_dirac enorm_lt_top)
    (integrable_dirac enorm_lt_top), integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

lemma part2 : ¬ ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (f : X × X → ℝ), LipschitzWith 2 f →
      ∃ B : ℝ≥0∞ → ℝ,
        ∀ (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
          (J : Measure (X × X)), OMA.S_mo_312334.IsCoupling P Q J → J ≠ P.prod Q →
          Integrable f (P.prod Q) → Integrable f J →
          OMA.S_mo_312334.meanGap P Q J f ≤ B (OMA.S_mo_312334.W₁ P Q) := by
  intro h
  obtain ⟨B, hB⟩ := h ℝ (fun z => dist z.1 z.2) LipschitzWith.dist
  set t : ℝ := 2 * |B 0| + 2 with ht
  have := PP_prob t
  set P := PP t with hP
  have hd : Measurable (fun x : ℝ => (x, x)) := measurable_id.prodMk measurable_id
  set J := P.map (fun x : ℝ => (x, x)) with hJ
  have hc : OMA.S_mo_312334.IsCoupling P P J := by
    constructor
    · rw [hJ, Measure.map_map measurable_fst hd]; exact Measure.map_id
    · rw [hJ, Measure.map_map measurable_snd hd]; exact Measure.map_id
  have hfm : Measurable (fun z : ℝ × ℝ => dist z.1 z.2) := continuous_dist.measurable
  have IJ : ∫ z, dist z.1 z.2 ∂J = 0 := by
    rw [hJ, integral_map hd.aemeasurable hfm.aestronglyMeasurable]
    simp
  have intJ : Integrable (fun z : ℝ × ℝ => dist z.1 z.2) J := by
    rw [hJ, integrable_map_measure hfm.aestronglyMeasurable hd.aemeasurable]
    simp [Function.comp_def]
  have intPP : Integrable (fun z : ℝ × ℝ => dist z.1 z.2) (P.prod P) := by
    rw [integrable_prod_iff hfm.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall fun x => PP_int t _, PP_int t _⟩
  have IPP : ∫ z, dist z.1 z.2 ∂(P.prod P) = t / 2 := by
    rw [integral_prod _ intPP]
    simp only [hP, PP_integral]
    have ht0 : 0 ≤ t := by positivity
    simp [Real.dist_eq, abs_of_nonneg ht0]
  have tpos : 0 < t := by positivity
  have hne : J ≠ P.prod P := by
    intro e
    rw [e] at IJ
    rw [IJ] at IPP
    linarith
  have hW : OMA.S_mo_312334.W₁ P P = 0 := by
    apply le_antisymm _ (zero_le)
    unfold OMA.S_mo_312334.W₁
    refine iInf_le_of_le ⟨J, hc⟩ ?_
    simp only
    rw [hJ, lintegral_map continuous_edist.measurable hd]
    simp
  have := hB P P J hc hne intPP intJ
  rw [hW] at this
  unfold OMA.S_mo_312334.meanGap at this
  rw [IPP, IJ, sub_zero, abs_of_pos (by linarith)] at this
  have : B 0 ≤ |B 0| := le_abs_self _
  linarith

end OMA.P312334

open MeasureTheory OMA.P312334 in
theorem OMA.solution : type_of% @OMA.S_mo_312334.main := by
  refine ⟨?_, part2⟩
  intro X _ _ _ P Q _ _ J hJ _ K f hf hi1 hi2
  exact part1 X P Q J hJ K f hf hi1 hi2
