import OMAStatements.S_mo_133780
import Mathlib

namespace Mo133780

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ENNReal

variable {J : Type} [Fintype J]

noncomputable def sqN (x : ℝ) : ℝ≥0 := ⟨x ^ 2, sq_nonneg x⟩

lemma coe_sqN (x : ℝ) : ((sqN x : ℝ≥0) : ℝ) = x ^ 2 := rfl

lemma pi_gauss (v : J → ℝ≥0) (hv : ∀ j, v j ≠ 0) :
    Measure.pi (fun j => gaussianReal 0 (v j)) =
      (volume : Measure (J → ℝ)).withDensity
        (fun z => ENNReal.ofReal (∏ j, gaussianPDFReal 0 (v j) (z j))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have key : ∀ z : J → ℝ, (Set.univ.pi s).indicator
      (fun z => ENNReal.ofReal (∏ j, gaussianPDFReal 0 (v j) (z j))) z
      = ENNReal.ofReal (∏ j, (s j).indicator (gaussianPDFReal 0 (v j)) (z j)) := by
    intro z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [Set.indicator_of_mem (hz j (Set.mem_univ j))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
      obtain ⟨j, hj⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)]
      simp
  simp only [key]
  have hint : ∀ j, Integrable ((s j).indicator (gaussianPDFReal 0 (v j))) :=
    fun j => (integrable_gaussianPDFReal 0 (v j)).indicator (hs j)
  rw [← ofReal_integral_eq_lintegral_ofReal, volume_pi,
    integral_fintype_prod_eq_prod (fun j => (s j).indicator (gaussianPDFReal 0 (v j))),
    ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro j _
    rw [integral_indicator (hs j), gaussianReal_apply_eq_integral 0 (hv j)]
  · intro j _
    exact integral_nonneg fun x => Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg _ _ _) x
  · rw [volume_pi]
    exact Integrable.fintype_prod hint
  · exact Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun j _ =>
      Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg _ _ _) _

lemma map_sum (a : J → ℝ) (v : J → ℝ≥0) :
    (Measure.pi (fun j => gaussianReal 0 (v j))).map (fun z : J → ℝ => ∑ j, a j * z j)
      = gaussianReal 0 (∑ j, sqN (a j) * v j) := by
  have hm : Measurable (fun z : J → ℝ => ∑ j, a j * z j) := by fun_prop
  have : IsProbabilityMeasure
      ((Measure.pi (fun j => gaussianReal 0 (v j))).map (fun z : J → ℝ => ∑ j, a j * z j)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  have e : ∀ z : J → ℝ, cexp (t * ((∑ j, a j * z j : ℝ) : ℂ) * I)
      = ∏ j, cexp ((t * a j : ℝ) * (z j : ℂ) * I) := by
    intro z
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [e]
  rw [integral_fintype_prod_eq_prod (fun j (x : ℝ) => cexp ((t * a j : ℝ) * (x : ℂ) * I))]
  have h2 : ∀ j, ∫ x, cexp ((t * a j : ℝ) * (x : ℂ) * I) ∂gaussianReal 0 (v j)
      = cexp (-((a j ^ 2 * v j : ℝ) : ℂ) * t ^ 2 / 2) := by
    intro j
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  simp only [h2]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [coe_sqN, Finset.sum_div, Finset.sum_mul, Finset.sum_neg_distrib, neg_mul, neg_div]
  simp

lemma core (a : J → ℝ) (v : J → ℝ≥0) (hv : ∀ j, v j ≠ 0) (c p : ℝ) :
    (∫ z : J → ℝ, if 0 < c + ∑ j, a j * z j then
        p * ∏ j, gaussianPDFReal 0 (v j) (z j) else 0) =
      p * (if (∑ j, a j ^ 2 * (v j : ℝ)) = 0 then (if 0 < c then 1 else 0)
        else ∫ x in Set.Iic (c / Real.sqrt (∑ j, a j ^ 2 * (v j : ℝ))),
          gaussianPDFReal 0 1 x) := by
  have hL : Measurable (fun z : J → ℝ => ∑ j, a j * z j) := by fun_prop
  have hT : MeasurableSet {y : ℝ | 0 < c + y} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hS : MeasurableSet {z : J → ℝ | 0 < c + ∑ j, a j * z j} := hL hT
  have hw : (((∑ j, sqN (a j) * v j : ℝ≥0)) : ℝ)
      = ∑ j, a j ^ 2 * (v j : ℝ) := by
    push_cast
    simp only [coe_sqN]
  have h0 : (∫ z : J → ℝ, if 0 < c + ∑ j, a j * z j then
        p * ∏ j, gaussianPDFReal 0 (v j) (z j) else 0)
      = p * ∫ z : J → ℝ, if 0 < c + ∑ j, a j * z j then
        ∏ j, gaussianPDFReal 0 (v j) (z j) else 0 := by
    rw [← integral_const_mul]
    congr 1
    funext z
    split_ifs <;> simp
  have h1 : (Measure.pi (fun j => gaussianReal 0 (v j))).real
        {z : J → ℝ | 0 < c + ∑ j, a j * z j}
      = ∫ z : J → ℝ, if 0 < c + ∑ j, a j * z j then
        ∏ j, gaussianPDFReal 0 (v j) (z j) else 0 := by
    rw [← integral_indicator_one hS, pi_gauss v hv,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    funext z
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _)]
    by_cases h : 0 < c + ∑ j, a j * z j
    · simp [h]
    · simp [h]
  have h2 : (Measure.pi (fun j => gaussianReal 0 (v j))).real
        {z : J → ℝ | 0 < c + ∑ j, a j * z j}
      = (gaussianReal 0 (∑ j, sqN (a j) * v j)).real {y : ℝ | 0 < c + y} := by
    rw [← map_sum, map_measureReal_apply hL hT]
    rfl
  rw [h0, ← h1, h2, ← hw]
  congr 1
  by_cases hz : (∑ j, sqN (a j) * v j) = 0
  · rw [hz, gaussianReal_zero_var]
    simp [measureReal_def, Measure.dirac_apply' _ hT, Set.indicator]
    split_ifs <;> simp
  · have hz' : ((∑ j, sqN (a j) * v j : ℝ≥0) : ℝ) ≠ 0 := by
      exact_mod_cast hz
    rw [if_neg hz']
    set W : ℝ≥0 := ∑ j, sqN (a j) * v j with hW
    have hpos : 0 < Real.sqrt (W : ℝ) := Real.sqrt_pos.mpr (lt_of_le_of_ne W.2 (Ne.symm hz'))
    have hg : gaussianReal 0 W = (gaussianReal 0 1).map (fun x => -Real.sqrt (W : ℝ) * x) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext
        simp
    rw [hg, map_measureReal_apply (by fun_prop) hT, integral_Iic_eq_integral_Iio]
    have hset : (fun x => -Real.sqrt (W : ℝ) * x) ⁻¹' {y : ℝ | 0 < c + y}
        = Set.Iio (c / Real.sqrt (W : ℝ)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iio]
      rw [lt_div_iff₀ hpos]
      constructor <;> intro h <;> linarith
    rw [hset, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]

end Mo133780

theorem OMA.solution : type_of% @OMA.S_mo_133780.main := by
  intro n i a v hv t
  exact Mo133780.core (fun j : {j : Fin n // j ≠ i} => a j.1) (fun j => v j.1)
    (fun j => (hv j.1).ne') (a i * t) _
