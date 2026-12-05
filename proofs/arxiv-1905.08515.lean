import OMAStatements.S_arxiv_1905_08515
namespace OMA.X_arxiv_1905_08515
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem pdf_neg (v : ℝ≥0) (z : ℝ) : gaussianPDF 0 v (-z) = gaussianPDF 0 v z := by
  simp [gaussianPDF, gaussianPDFReal]

theorem pdf_pt (v : ℝ≥0) (s : ℝ) (hs : 0 ≤ s) (x : ℝ) (hx : s ≤ |x|) :
    gaussianPDF 0 v x ≤ ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * v))) * gaussianPDF 0 v (|x| - s) := by
  unfold gaussianPDF gaussianPDFReal
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  apply Real.exp_le_exp.mpr
  have hv : (0 : ℝ) ≤ 2 * (v : ℝ) := by positivity
  have key : s ^ 2 + (|x| - s) ^ 2 ≤ (x - 0) ^ 2 := by
    have : (x - 0) ^ 2 = |x| ^ 2 := by rw [sub_zero, sq_abs]
    rw [this]; nlinarith
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hv
  simp only [sub_zero] at key ⊢
  linarith

theorem half_sum (v : ℝ≥0) (hv : v ≠ 0) :
    (∫⁻ y in Set.Ici (0:ℝ), gaussianPDF 0 v y) + (∫⁻ y in Set.Iic (0:ℝ), gaussianPDF 0 v y) = 1 := by
  have h : ∫⁻ y in Set.Iic (0:ℝ), gaussianPDF 0 v y = ∫⁻ y in (Set.Ici (0:ℝ))ᶜ, gaussianPDF 0 v y := by
    rw [Set.compl_Ici]
    exact setLIntegral_congr Iio_ae_eq_Iic.symm
  rw [h, lintegral_add_compl _ measurableSet_Ici, lintegral_gaussianPDF_eq_one 0 hv]

theorem shift_right (v : ℝ≥0) (s : ℝ) :
    ∫⁻ x in Set.Ici s, gaussianPDF 0 v (x - s) = ∫⁻ y in Set.Ici (0:ℝ), gaussianPDF 0 v y := by
  have hmp : MeasurePreserving (fun x : ℝ => x - s) volume volume := measurePreserving_sub_right volume s
  have := hmp.setLIntegral_comp_preimage (s := Set.Ici (0:ℝ)) measurableSet_Ici
    (measurable_gaussianPDF 0 v)
  rw [← this]
  congr 1
  ext x; simp

theorem shift_left (v : ℝ≥0) (s : ℝ) :
    ∫⁻ x in Set.Iic (-s), gaussianPDF 0 v (x + s) = ∫⁻ y in Set.Iic (0:ℝ), gaussianPDF 0 v y := by
  have hmp : MeasurePreserving (fun x : ℝ => x + s) volume volume := measurePreserving_add_right volume s
  have := hmp.setLIntegral_comp_preimage (s := Set.Iic (0:ℝ)) measurableSet_Iic
    (measurable_gaussianPDF 0 v)
  rw [← this]
  congr 1
  ext x; simp

theorem tail (v : ℝ≥0) (hv : v ≠ 0) (s : ℝ) (hs : 0 ≤ s) :
    gaussianReal 0 v {x | s ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * v))) := by
  set c := ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * v)))
  have hA : MeasurableSet {x : ℝ | s ≤ |x|} := measurableSet_le measurable_const continuous_abs.measurable
  rw [gaussianReal_apply 0 hv]
  have hI : ∫⁻ x in {x : ℝ | s ≤ |x|}, gaussianPDF 0 v (|x| - s) ≤ 1 := by
    have hsub : {x : ℝ | s ≤ |x|} ⊆ Set.Ici s ∪ Set.Iic (-s) := by
      intro x hx
      rcases le_abs'.mp (show s ≤ |x| from hx) with h | h
      · right; simp only [Set.mem_Iic]; linarith
      · left; exact h
    calc ∫⁻ x in {x : ℝ | s ≤ |x|}, gaussianPDF 0 v (|x| - s)
        ≤ ∫⁻ x in Set.Ici s ∪ Set.Iic (-s), gaussianPDF 0 v (|x| - s) := lintegral_mono_set hsub
      _ ≤ (∫⁻ x in Set.Ici s, gaussianPDF 0 v (|x| - s)) + (∫⁻ x in Set.Iic (-s), gaussianPDF 0 v (|x| - s)) :=
          lintegral_union_le _ _ _
      _ = (∫⁻ x in Set.Ici s, gaussianPDF 0 v (x - s)) + (∫⁻ x in Set.Iic (-s), gaussianPDF 0 v (x + s)) := by
          congr 1
          · refine setLIntegral_congr_fun measurableSet_Ici (fun x hx => ?_)
            rw [abs_of_nonneg (le_trans hs hx)]
          · refine setLIntegral_congr_fun measurableSet_Iic (fun x hx => ?_)
            simp only [Set.mem_Iic] at hx
            rw [abs_of_nonpos (by linarith), ← pdf_neg]
            congr 1; ring
      _ = 1 := by rw [shift_right, shift_left, half_sum v hv]
  calc ∫⁻ x in {x : ℝ | s ≤ |x|}, gaussianPDF 0 v x
      ≤ ∫⁻ x in {x : ℝ | s ≤ |x|}, c * gaussianPDF 0 v (|x| - s) :=
        setLIntegral_mono' hA (fun x hx => pdf_pt v s hs x hx)
    _ = c * ∫⁻ x in {x : ℝ | s ≤ |x|}, gaussianPDF 0 v (|x| - s) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ c * 1 := by gcongr
    _ = c := mul_one c

end OMA.X_arxiv_1905_08515

namespace OMA.X_arxiv_1905_08515
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem one_bound (v : ℝ≥0) (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) (hvc : (v : ℝ) ≤ c ^ 2) :
    gaussianReal 0 v {x | c * t ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  rcases eq_or_lt_of_le ht with h0 | hpos
  · subst h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var]
    have hA : MeasurableSet {x : ℝ | c * t ≤ |x|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    rw [Measure.dirac_apply' _ hA]
    have : (0:ℝ) ∉ {x : ℝ | c * t ≤ |x|} := by
      simp only [Set.mem_ofPred_eq, abs_zero, not_le]; positivity
    rw [Set.indicator_of_notMem this]
    exact zero_le
  · refine (tail v hv (c * t) (by positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hv0 : (0 : ℝ) < v := by
      have := (NNReal.coe_pos).mpr (pos_iff_ne_zero.mpr hv); exact this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (v : ℝ) * t ^ 2 ≤ c ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hvc (sq_nonneg t)
    nlinarith

end OMA.X_arxiv_1905_08515

open OMA.X_arxiv_1905_08515 MeasureTheory ProbabilityTheory ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08515.main := by
  intro Ω X ι _ _ _ P _ ν u Z c t hc ht hu hZ hlaw
  have hA : MeasurableSet {x : ℝ | c * t ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hset : {ω | ∃ i, c * t ≤ |Z i ω|} = ⋃ i, Z i ⁻¹' {x : ℝ | c * t ≤ |x|} := by
    ext ω; simp
  rw [hset]
  refine (measure_iUnion_fintype_le P _).trans ?_
  have hb : ∀ i, P (Z i ⁻¹' {x : ℝ | c * t ≤ |x|}) ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
    intro i
    rw [← Measure.map_apply (hZ i) hA, hlaw i]
    apply one_bound _ c t hc ht
    have h1 : ((‖u i‖₊ ^ 2 : NNReal) : ℝ) = ‖u i‖ ^ 2 := by simp
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
  calc ∑ i, P (Z i ⁻¹' {x : ℝ | c * t ≤ |x|})
      ≤ ∑ _i : ι, ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := Finset.sum_le_sum (fun i _ => hb i)
    _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
