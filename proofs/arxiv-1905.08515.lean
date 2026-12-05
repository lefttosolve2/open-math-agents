import OMAStatements.S_arxiv_1905_08515

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace OMA.S_arxiv_1905_08515

lemma measurableSet_abs_tail (a : ℝ) : MeasurableSet {x : ℝ | a ≤ |x|} :=
  measurableSet_le measurable_const (by fun_prop)

lemma standardGaussian_abs_tail {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 1 {x : ℝ | t ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  classical
  let f := gaussianPDFReal 0 1
  have hf : Integrable f volume := integrable_gaussianPDFReal 0 1
  have habs (x : ℝ) : f |x| = f x := by
    simp [f, gaussianPDFReal]
  have htwo (a : ℝ) (ha : 0 ≤ a) :
      (∫ x in {x : ℝ | a ≤ |x|}, f x) = 2 * ∫ x in Ici a, f x := by
    have hIndicator : (fun x : ℝ ↦ (Ici a).indicator f |x|) =
        {x : ℝ | a ≤ |x|}.indicator f := by
      ext x
      simp only [indicator_apply, mem_Ici, mem_ofPred_eq, habs]
    have h := integral_comp_abs (f := (Ici a).indicator f)
    rw [hIndicator, integral_indicator (measurableSet_abs_tail a), ← integral_Ici_eq_integral_Ioi,
      integral_indicator measurableSet_Ici,
      Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr ha)] at h
    exact h
  have hmass : 2 * (∫ x in Ici (0 : ℝ), f x) = 1 := by
    have h := htwo 0 le_rfl
    have hall : {x : ℝ | 0 ≤ |x|} = univ := by simp
    rw [hall, Measure.restrict_univ] at h
    exact h.symm.trans (integral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero)
  have hpre : (fun x : ℝ ↦ x + t) ⁻¹' Ici t = Ici 0 := by
    ext x
    simp
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) t).setIntegral_preimage_emb
    (Homeomorph.addRight t).measurableEmbedding f (Ici t)
  rw [hpre] at hshift
  have htail : (∫ x in Ici t, f x) ≤
      Real.exp (-(t ^ 2) / 2) * (∫ x in Ici (0 : ℝ), f x) := by
    rw [← hshift, ← integral_const_mul]
    refine setIntegral_mono_on (hf.comp_add_right t).integrableOn
      (hf.const_mul _).integrableOn measurableSet_Ici ?_
    intro x hx
    change 0 ≤ x at hx
    simp only [f, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    calc
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(t ^ 2) / 2 + -(x ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          nlinarith [mul_nonneg ht hx])) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  rw [gaussianReal_apply_eq_integral _ one_ne_zero, htwo t ht]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2 * (Real.exp (-(t ^ 2) / 2) * ∫ x in Ici (0 : ℝ), f x) := by gcongr
    _ = _ := by rw [mul_left_comm, hmass, mul_one]

lemma gaussian_abs_tail {s : ℝ≥0} {c t : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) (hsc : (s : ℝ) ≤ c) :
    gaussianReal 0 (s ^ 2) {x : ℝ | c * t ≤ |x|} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp
  by_cases hs : s = 0
  · have hct := mul_pos hc ht'
    have hnot : (0 : ℝ) ∉ {x : ℝ | c * t ≤ |x|} := by
      simpa using hct
    simp [hs, gaussianReal_zero_var, Measure.dirac_apply, hnot]
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
  have hscale : (gaussianReal 0 1).map (fun x : ℝ ↦ (s : ℝ) * x) =
      gaussianReal 0 (s ^ 2) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
  rw [← hscale, Measure.map_apply (by fun_prop) (measurableSet_abs_tail _)]
  refine (measure_mono ?_).trans (standardGaussian_abs_tail ht)
  intro x hx
  change c * t ≤ |(s : ℝ) * x| at hx
  change t ≤ |x|
  rw [abs_mul, abs_of_nonneg hs'.le] at hx
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hsc ht).trans hx) hs'

end OMA.S_arxiv_1905_08515

open OMA.S_arxiv_1905_08515

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08515.main := by
  classical
  intro Ω X ι _ _ _ P _ ν u Z c t hc ht hu hZ hLaw
  have htail (i : ι) : P {ω | c * t ≤ |Z i ω|} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
    change P (Z i ⁻¹' {x : ℝ | c * t ≤ |x|}) ≤ _
    rw [← Measure.map_apply (hZ i) (measurableSet_abs_tail _), hLaw i]
    exact gaussian_abs_tail hc ht (hu i)
  calc
    P {ω | ∃ i, c * t ≤ |Z i ω|} = P (⋃ i, {ω | c * t ≤ |Z i ω|}) := by
      congr 1
      ext ω
      simp
    _ ≤ ∑' i, P {ω | c * t ≤ |Z i ω|} := measure_iUnion_le _
    _ = ∑ i, P {ω | c * t ≤ |Z i ω|} := tsum_fintype _
    _ ≤ ∑ _i : ι, ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) :=
      Finset.sum_le_sum fun i _ ↦ htail i
    _ = _ := by simp [nsmul_eq_mul]
