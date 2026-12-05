import OMAStatements.S_arxiv_1905_08515
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.P190508515

theorem pdf_shift_le (v : ℝ≥0) (a y s : ℝ) (h : y ^ 2 + a ^ 2 ≤ (y + s) ^ 2) :
    gaussianPDF 0 v (y + s) ≤
      ENNReal.ofReal (Real.exp (-(a ^ 2) / (2 * v))) * gaussianPDF 0 v y := by
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianPDFReal
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  simp only [sub_zero]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem tail_bound (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) (ha : 0 ≤ a) :
    gaussianReal 0 v {x | a ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2) / (2 * v))) := by
  set K := ENNReal.ofReal (Real.exp (-(a ^ 2) / (2 * v))) with hK
  have hsub : {x : ℝ | a ≤ |x|} ⊆ Set.Ici a ∪ Set.Iic (-a) := by
    intro x hx
    have hx' : a ≤ |x| := hx
    rcases le_abs.mp hx' with h | h
    · left; exact h
    · right; simp only [Set.mem_Iic]; linarith
  have h1 : gaussianReal 0 v (Set.Ici a) ≤ K * ∫⁻ y in Set.Ici 0, gaussianPDF 0 v y := by
    rw [gaussianReal_apply 0 hv, ← lintegral_indicator measurableSet_Ici,
      ← lintegral_indicator measurableSet_Ici, ← lintegral_add_right_eq_self _ a,
      ← lintegral_const_mul K ((measurable_gaussianPDF 0 v).indicator measurableSet_Ici)]
    apply lintegral_mono
    intro y
    beta_reduce
    by_cases hy : 0 ≤ y
    · have m1 : y + a ∈ Set.Ici a := Set.mem_Ici.mpr (by linarith)
      have m2 : y ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hy
      rw [Set.indicator_of_mem m1, Set.indicator_of_mem m2]
      exact pdf_shift_le v a y a (by nlinarith)
    · have m1 : y + a ∉ Set.Ici a := fun h => hy (by linarith [Set.mem_Ici.mp h])
      rw [Set.indicator_of_notMem m1]
      exact bot_le
  have h2 : gaussianReal 0 v (Set.Iic (-a)) ≤ K * ∫⁻ y in Set.Iic 0, gaussianPDF 0 v y := by
    rw [gaussianReal_apply 0 hv, ← lintegral_indicator measurableSet_Iic,
      ← lintegral_indicator measurableSet_Iic, ← lintegral_add_right_eq_self _ (-a),
      ← lintegral_const_mul K ((measurable_gaussianPDF 0 v).indicator measurableSet_Iic)]
    apply lintegral_mono
    intro y
    beta_reduce
    by_cases hy : y ≤ 0
    · have m1 : y + -a ∈ Set.Iic (-a) := Set.mem_Iic.mpr (by linarith)
      have m2 : y ∈ Set.Iic (0 : ℝ) := Set.mem_Iic.mpr hy
      rw [Set.indicator_of_mem m1, Set.indicator_of_mem m2]
      exact pdf_shift_le v a y (-a) (by nlinarith)
    · have m1 : y + -a ∉ Set.Iic (-a) := fun h => hy (by linarith [Set.mem_Iic.mp h])
      rw [Set.indicator_of_notMem m1]
      exact bot_le
  have h3 : (∫⁻ y in Set.Ici (0 : ℝ), gaussianPDF 0 v y) +
      (∫⁻ y in Set.Iic (0 : ℝ), gaussianPDF 0 v y) = 1 := by
    rw [← setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))), ← Set.compl_Ici,
      lintegral_add_compl _ measurableSet_Ici, lintegral_gaussianPDF_eq_one 0 hv]
  calc gaussianReal 0 v {x | a ≤ |x|}
      ≤ gaussianReal 0 v (Set.Ici a ∪ Set.Iic (-a)) := measure_mono hsub
    _ ≤ gaussianReal 0 v (Set.Ici a) + gaussianReal 0 v (Set.Iic (-a)) := measure_union_le _ _
    _ ≤ K * (∫⁻ y in Set.Ici 0, gaussianPDF 0 v y) + K * (∫⁻ y in Set.Iic 0, gaussianPDF 0 v y) :=
        add_le_add h1 h2
    _ = K := by rw [← mul_add, h3, mul_one]

theorem index_bound (σ : ℝ≥0) (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) (hσ : (σ : ℝ) ≤ c) :
    gaussianReal 0 (σ ^ 2) {x | c * t ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  rcases ht.eq_or_lt with ht0 | htpos
  · subst ht0
    have h1 : ENNReal.ofReal (Real.exp (-((0 : ℝ) ^ 2) / 2)) = 1 := by simp
    rw [h1]
    exact prob_le_one
  have hct : 0 < c * t := mul_pos hc htpos
  by_cases hσ0 : σ = 0
  · subst hσ0
    have hmeas : MeasurableSet {x : ℝ | c * t ≤ |x|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hnot : (0 : ℝ) ∉ {x : ℝ | c * t ≤ |x|} := by
      intro h
      have h' : c * t ≤ |(0 : ℝ)| := h
      rw [abs_zero] at h'
      linarith
    have : gaussianReal 0 ((0 : ℝ≥0) ^ 2) {x : ℝ | c * t ≤ |x|} = 0 := by
      rw [zero_pow two_ne_zero, gaussianReal_zero_var, Measure.dirac_apply' _ hmeas,
        Set.indicator_of_notMem hnot]
    rw [this]
    exact bot_le
  · have hσpos : (0 : ℝ) < σ := by
      have : 0 < σ := pos_iff_ne_zero.mpr hσ0
      exact_mod_cast this
    have hv : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ0
    refine (tail_bound (σ ^ 2) hv (c * t) hct.le).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [NNReal.coe_pow, neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : (σ : ℝ) ^ 2 ≤ c ^ 2 := by nlinarith
    have h2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith

end OMA.P190508515

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08515.main := by
  intro Ω X ι _ _ _ P _ ν u Z c t hc ht hu hZ hlaw
  have hset : {ω | ∃ i, c * t ≤ |Z i ω|} = ⋃ i, {ω | c * t ≤ |Z i ω|} := by
    ext ω
    simp
  have hmeas : MeasurableSet {x : ℝ | c * t ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [hset]
  refine (measure_iUnion_fintype_le P _).trans ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), P {ω | c * t ≤ |Z i ω|} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
    intro i _
    have h1 : P {ω | c * t ≤ |Z i ω|} = (P.map (Z i)) {x : ℝ | c * t ≤ |x|} := by
      rw [Measure.map_apply (hZ i) hmeas]
      rfl
    rw [h1, hlaw i]
    exact OMA.P190508515.index_bound ‖u i‖₊ c t hc ht (by simpa using hu i)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
