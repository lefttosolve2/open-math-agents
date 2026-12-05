import OMAStatements.S_arxiv_1905_08515

namespace OMA.P_arxiv_1905_08515

open OMA.S_arxiv_1905_08515 MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private lemma gaussian_abs_tail_le {σ : ℝ≥0} {c t : ℝ} (hσc : (σ : ℝ) ≤ c) (hc : 0 < c) (ht : 0 ≤ t) :
    gaussianReal 0 (σ ^ 2) {x : ℝ | c * t ≤ |x|} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  by_cases hσ0 : σ = 0
  · rw [hσ0, zero_pow (by norm_num), gaussianReal_zero_var]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have hct : 0 < c * t := mul_pos hc (lt_of_le_of_ne ht (Ne.symm ht0))
      have hnotmem : (0 : ℝ) ∉ {x : ℝ | c * t ≤ |x|} := by
        simp [not_le.mpr hct]
      rw [Measure.dirac_apply' _ (isClosed_le continuous_const continuous_abs).measurableSet,
        Set.indicator_of_notMem hnotmem]
      exact bot_le
  · have hσ_pos : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ0)
    let v : ℝ≥0 := σ ^ 2
    have hv_ne : v ≠ 0 := pow_ne_zero 2 hσ0
    have hsub : {x : ℝ | c * t ≤ |x|} ⊆ Ici ((σ : ℝ) * t) ∪ Iic (-((σ : ℝ) * t)) := by
      intro x hx
      have hle : (σ : ℝ) * t ≤ |x| := (mul_le_mul_of_nonneg_right hσc ht).trans hx
      rw [le_abs] at hle
      rcases hle with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (show x ≤ -((σ : ℝ) * t) by linarith)
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans ?_
    have hneg : ∀ a : ℝ, ∫⁻ x in Iic (-a), ENNReal.ofReal (gaussianPDFReal 0 v x) =
        ∫⁻ x in Ici a, ENNReal.ofReal (gaussianPDFReal 0 v x) := fun a => by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ici]
      rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding]
      refine lintegral_congr fun x => ?_
      by_cases hx : a ≤ x
      · have hx' : -x ≤ -a := neg_le_neg hx
        simp only [Set.indicator_of_mem (show -x ∈ Iic (-a) from hx'),
          Set.indicator_of_mem (show x ∈ Ici a from hx)]
        congr 1
        simp [gaussianPDFReal]
      · have hx' : ¬ (-x ≤ -a) := fun h => hx (le_of_neg_le_neg h)
        simp only [Set.indicator_of_notMem (show -x ∉ Iic (-a) from hx'),
          Set.indicator_of_notMem (show x ∉ Ici a from hx)]
    -- Compute gaussianReal 0 v (Ici (σ * t)) and gaussianReal 0 v (Iic (-(σ * t))) via density
    have hsym : gaussianReal 0 v (Iic (-((σ : ℝ) * t))) = gaussianReal 0 v (Ici ((σ : ℝ) * t)) := by
      rw [gaussianReal_of_var_ne_zero 0 hv_ne, withDensity_apply _ measurableSet_Iic,
        withDensity_apply _ measurableSet_Ici]
      simp only [gaussianPDF_def]
      exact hneg ((σ : ℝ) * t)
    rw [hsym, ← two_mul]
    rw [gaussianReal_of_var_ne_zero 0 hv_ne, withDensity_apply _ measurableSet_Ici]
    simp only [gaussianPDF_def]
    -- Translate x = σ * t + u on u ∈ Ici 0
    have htrans : ∫⁻ x in Ici ((σ : ℝ) * t), ENNReal.ofReal (gaussianPDFReal 0 v x) =
        ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 v (u + (σ : ℝ) * t)) := by
      have h1 := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun x => (Ici ((σ : ℝ) * t)).indicator (fun y => ENNReal.ofReal (gaussianPDFReal 0 v y)) x)
        ((σ : ℝ) * t)
      rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
      rw [← h1]
      congr 1
      funext u
      by_cases hu : 0 ≤ u
      · have hu' : (σ : ℝ) * t ≤ u + (σ : ℝ) * t := by linarith
        simp [Set.indicator_of_mem, mem_Ici, hu, hu']
      · have hu' : ¬ ((σ : ℝ) * t ≤ u + (σ : ℝ) * t) := by linarith
        simp [Set.indicator_of_notMem, mem_Ici, hu, hu']
    rw [htrans]
    have hpt : ∀ u ∈ Ici (0 : ℝ),
        ENNReal.ofReal (gaussianPDFReal 0 v (u + (σ : ℝ) * t)) ≤
          ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) * ENNReal.ofReal (gaussianPDFReal 0 v u) := by
      intro u hu
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      simp only [gaussianPDFReal, sub_zero, v, NNReal.coe_pow]
      have hmul : Real.exp (-(t ^ 2) / 2) *
          ((Real.sqrt (2 * Real.pi * (σ : ℝ) ^ 2))⁻¹ * Real.exp (-u ^ 2 / (2 * (σ : ℝ) ^ 2))) =
          (Real.sqrt (2 * Real.pi * (σ : ℝ) ^ 2))⁻¹ * Real.exp (-(t ^ 2) / 2 + -u ^ 2 / (2 * (σ : ℝ) ^ 2)) := by
        rw [Real.exp_add]; ring
      rw [hmul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hexp_eq : -(u + (σ : ℝ) * t) ^ 2 / (2 * (σ : ℝ) ^ 2) =
          -(t ^ 2) / 2 + -u ^ 2 / (2 * (σ : ℝ) ^ 2) - u * t / (σ : ℝ) := by
        field_simp [hσ_pos.ne']
        ring
      rw [hexp_eq]
      have hnn : 0 ≤ u * t / (σ : ℝ) := div_nonneg (mul_nonneg hu ht) hσ_pos.le
      linarith
    have hle_int : ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 v (u + (σ : ℝ) * t)) ≤
        ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) *
          ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 v u) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono_ae' measurableSet_Ici (Filter.Eventually.of_forall hpt)
    -- Show 2 * ∫_{Ici 0} gaussianPDFReal 0 v = 1
    have hhalf : 2 * ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 v u) = 1 := by
      have hsym0 : ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 v u) =
          ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 v u) := by
        simpa only [neg_zero] using hneg 0
      have htot : gaussianReal 0 v univ = 1 := measure_univ
      have hunion : (univ : Set ℝ) = Iio 0 ∪ Ici 0 := (Iio_union_Ici).symm
      have hnull0 : gaussianReal 0 v {0} = 0 :=
        gaussianReal_absolutelyContinuous 0 hv_ne Real.volume_singleton
      have hiio : gaussianReal 0 v (Iic 0) = gaussianReal 0 v (Iio 0) := by
        have hEq : Iic (0 : ℝ) = Iio 0 ∪ {0} := (Iio_union_right (a := (0 : ℝ))).symm
        have hdisj : Disjoint (Iio (0 : ℝ)) {0} :=
          Set.disjoint_singleton_right.mpr (by simp)
        rw [hEq, measure_union hdisj (measurableSet_singleton 0), hnull0, add_zero]
      have hdisj2 : Disjoint (Iio (0 : ℝ)) (Ici 0) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge (mem_Ici.mp hx2) (mem_Iio.mp hx1)
      have hsum : gaussianReal 0 v (Iic 0) + gaussianReal 0 v (Ici 0) = 1 := by
        rw [hiio, ← measure_union hdisj2 measurableSet_Ici, ← hunion, htot]
      rw [gaussianReal_of_var_ne_zero 0 hv_ne, withDensity_apply _ measurableSet_Iic,
        withDensity_apply _ measurableSet_Ici] at hsum
      simp only [gaussianPDF_def] at hsum
      rw [hsym0, ← two_mul] at hsum
      exact hsum
    calc 2 * ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 v (u + (σ : ℝ) * t))
        ≤ 2 * (ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) *
            ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 v u)) :=
          mul_le_mul_of_nonneg_left hle_int bot_le
      _ = ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) *
            (2 * ∫⁻ u in Ici (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 v u)) := by ring
      _ = ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by rw [hhalf, mul_one]

theorem solution : type_of% @OMA.S_arxiv_1905_08515.main := by
  intro Ω X ι _ _ _ P _ ν u Z c t hc ht hu hmeas hlaw
  have hunion : {ω : Ω | ∃ i : ι, c * t ≤ |Z i ω|} = ⋃ i : ι, {ω : Ω | c * t ≤ |Z i ω|} := by
    ext ω; simp
  rw [hunion]
  refine (measure_iUnion_fintype_le P _).trans ?_
  have hterm : ∀ i : ι, P {ω : Ω | c * t ≤ |Z i ω|} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
    intro i
    have hpre : {ω : Ω | c * t ≤ |Z i ω|} = Z i ⁻¹' {x : ℝ | c * t ≤ |x|} := rfl
    rw [hpre]
    have hset_meas : MeasurableSet {x : ℝ | c * t ≤ |x|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    rw [← Measure.map_apply (hmeas i) hset_meas, hlaw i]
    exact gaussian_abs_tail_le (σ := ‖u i‖₊) (hu i) hc ht
  calc ∑ i : ι, P {ω : Ω | c * t ≤ |Z i ω|}
      ≤ ∑ _i : ι, ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := Finset.sum_le_sum fun i _ => hterm i
    _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end OMA.P_arxiv_1905_08515

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08515.main :=
  OMA.P_arxiv_1905_08515.solution
