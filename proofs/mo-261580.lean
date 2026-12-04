import OMAStatements.S_mo_261580

namespace OMA.X_mo_261580

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_261580
open scoped ENNReal

private theorem exp_Iic {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expMeasure r (Iic x) = ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(r*x)) else 0) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change ENNReal.ofReal ((expMeasure r).real (Iic x)) = _
  rw [← cdf_eq_real, cdf_expMeasure_eq hr]

private theorem exp_Ioi {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expMeasure r (Ioi x) = ENNReal.ofReal (if 0 ≤ x then Real.exp (-(r*x)) else 1) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change ENNReal.ofReal ((expMeasure r).real (Ioi x)) = _
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, cdf_expMeasure_eq hr]
  split_ifs <;> congr 1 <;> ring

private noncomputable def m : Measure ℝ := expMeasure 1

private instance : IsProbabilityMeasure m := isProbabilityMeasure_expMeasure zero_lt_one

private theorem min_law : (m.prod m).map (fun z : ℝ×ℝ => min z.1 z.2) = expMeasure 2 := by
  let F : ℝ×ℝ → ℝ := fun z => min z.1 z.2
  have hF : Measurable F := by fun_prop
  have : IsProbabilityMeasure ((m.prod m).map F) := Measure.isProbabilityMeasure_map hF.aemeasurable
  have : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure (by norm_num)
  apply Measure.ext_of_Iic
  intro x
  have hI : F ⁻¹' Ioi x = Ioi x ×ˢ Ioi x := by
    ext z
    simp [F]
  have hh : ((m.prod m).map F) (Ioi x) = expMeasure 2 (Ioi x) := by
    rw [Measure.map_apply hF measurableSet_Ioi, hI, Measure.prod_prod, m,
      exp_Ioi zero_lt_one, exp_Ioi (by norm_num : (0:ℝ)<2)]
    split_ifs with hx
    · rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
      congr 1
      ring_nf
    · simp
  change ((m.prod m).map F) (Iic x) = expMeasure 2 (Iic x)
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, measure_univ, hh]

private abbrev Space := ℝ × (ℝ × ℝ)

private noncomputable def μ : Measure Space := m.prod (m.prod m)

private instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

private def pair₁ (z : Space) : ℝ×ℝ := (z.1,z.2.1)
private def pair₂ (z : Space) : ℝ×ℝ := (z.1,z.2.2)

private theorem pair₁_law : μ.map pair₁ = m.prod m := by
  change (m.prod (m.prod m)).map (Prod.map id Prod.fst) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
    Measure.map_fst_prod, measure_univ, one_smul]

private theorem pair₂_law : μ.map pair₂ = m.prod m := by
  change (m.prod (m.prod m)).map (Prod.map id Prod.snd) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
    Measure.map_snd_prod, measure_univ, one_smul]

private noncomputable def upper (z : Space) : ℝ :=
  z.1 + if 0 < z.2.1 then z.2.1 else 1

private theorem upper_measurable : Measurable upper := by
  unfold upper
  have hm : Measurable (fun z : Space => z.2.1) := by fun_prop
  exact measurable_fst.add (Measurable.ite (measurableSet_lt measurable_const hm) hm measurable_const)

private theorem upper_ae : upper =ᵐ[μ] fun z : Space => z.1+z.2.1 := by
  have hmap : μ.map (fun z : Space => z.2.1) = m := by
    change μ.map (Prod.snd ∘ pair₁) = _
    rw [← Measure.map_map measurable_snd (show Measurable pair₁ by unfold pair₁; fun_prop),
      pair₁_law, Measure.map_snd_prod, measure_univ, one_smul]
  have hae : ∀ᵐ z ∂μ, 0 < z.2.1 := by
    rw [ae_iff]
    rw [show {z : Space | ¬ 0 < z.2.1} = (fun z : Space => z.2.1) ⁻¹' Iic 0 by ext; simp]
    rw [← Measure.map_apply (by fun_prop) measurableSet_Iic, hmap, m, exp_Iic zero_lt_one]
    norm_num
  filter_upwards [hae] with z hz
  simp [upper,hz]

private def lower₁ (z : Space) : ℝ := min z.1 z.2.1
private def lower₂ (z : Space) : ℝ := min z.1 z.2.2

private theorem upper_law : μ.map upper = hypoexp [1,1] := by
  rw [Measure.map_congr upper_ae]
  change μ.map ((fun z : ℝ×ℝ => z.1+z.2) ∘ pair₁) = _
  rw [← Measure.map_map (by fun_prop) (show Measurable pair₁ by unfold pair₁; fun_prop), pair₁_law]
  rfl

private theorem lower₁_law : μ.map lower₁ = hypoexp [2] := by
  change μ.map ((fun z : ℝ×ℝ => min z.1 z.2) ∘ pair₁) = _
  rw [← Measure.map_map (by fun_prop) (show Measurable pair₁ by unfold pair₁; fun_prop), pair₁_law,
    min_law]
  rfl

private theorem lower₂_law : μ.map lower₂ = hypoexp [2] := by
  change μ.map ((fun z : ℝ×ℝ => min z.1 z.2) ∘ pair₂) = _
  rw [← Measure.map_map (by fun_prop) (show Measurable pair₂ by unfold pair₂; fun_prop), pair₂_law,
    min_law]
  rfl

private theorem strict_upper (z : Space) : z.1 < upper z := by
  unfold upper
  split_ifs with h <;> linarith

private theorem first_cdf (t : ℝ) :
    (μ.map (fun z => upper z - lower₁ z)) (Iic t) = m (Iic t) * m (Iic t) := by
  have h₁ : (fun z => upper z - lower₁ z) =ᵐ[μ]
      (fun z : ℝ×ℝ => max z.1 z.2) ∘ pair₁ := by
    filter_upwards [upper_ae] with z hz
    change upper z - min z.1 z.2.1 = max z.1 z.2.1
    rw [hz]
    rcases le_total z.1 z.2.1 with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h]
  have hpre : (fun z : ℝ×ℝ => max z.1 z.2) ⁻¹' Iic t = Iic t ×ˢ Iic t := by
    ext z
    change max z.1 z.2 ≤ t ↔ z.1 ≤ t ∧ z.2 ≤ t
    exact max_le_iff
  rw [Measure.map_congr h₁, ← Measure.map_map (by fun_prop)
    (show Measurable pair₁ by unfold pair₁; fun_prop), pair₁_law,
    Measure.map_apply (by fun_prop) measurableSet_Iic, hpre, Measure.prod_prod]

private theorem second_cdf (s t : ℝ) :
    m (Iic s) * (m (Iic t) * m (Ioi s)) ≤ (μ.map (fun z => upper z - lower₂ z)) (Iic t) := by
  have h₁ : (fun z => upper z - lower₂ z) =ᵐ[μ]
      fun z : Space => z.1+z.2.1-min z.1 z.2.2 := by
    filter_upwards [upper_ae] with z hz
    simp [hz,lower₂]
  rw [Measure.map_congr h₁, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hsubset : Iic s ×ˢ (Iic t ×ˢ Ioi s) ⊆
      (fun z : Space => z.1+z.2.1-min z.1 z.2.2) ⁻¹' Iic t := by
    intro z hz
    obtain ⟨hs,ht,hw⟩ := hz
    change z.1+z.2.1-min z.1 z.2.2 ≤ t
    rw [min_eq_left (hs.trans hw.le)]
    simpa using ht
  simpa [μ, Measure.prod_prod] using measure_mono (μ := μ) hsubset

private theorem different : μ.map (fun z => upper z-lower₁ z) ≠
    μ.map (fun z => upper z-lower₂ z) := by
  let s := Real.log 2
  let t := Real.log (8/7)
  have hs : 0 ≤ s := Real.log_nonneg (by norm_num)
  have ht : 0 ≤ t := Real.log_nonneg (by norm_num)
  have ht₁ : m (Iic t) = ENNReal.ofReal (1/8) := by
    rw [m, exp_Iic zero_lt_one, if_pos ht, one_mul, Real.exp_neg,
      Real.exp_log (by norm_num : 0 < (8:ℝ)/7)]
    norm_num
  have hs₁ : m (Iic s) = ENNReal.ofReal (1/2) := by
    rw [m, exp_Iic zero_lt_one, if_pos hs, one_mul, Real.exp_neg,
      Real.exp_log (by norm_num : 0 < (2:ℝ))]
    norm_num
  have hs₂ : m (Ioi s) = ENNReal.ofReal (1/2) := by
    rw [m, exp_Ioi zero_lt_one, if_pos hs, one_mul, Real.exp_neg,
      Real.exp_log (by norm_num : 0 < (2:ℝ))]
    norm_num
  intro he
  have h := second_cdf s t
  rw [← he, first_cdf, ht₁, hs₁, hs₂] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1:ℝ)/8),
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1:ℝ)/2)] at h'
  norm_num at h'

theorem result : ¬ (type_of% @OMA.S_mo_261580.main) := by
  intro h
  apply different
  exact h [1,1] [2] (by decide) (by decide) (by norm_num) (by norm_num) Space μ
    upper lower₁ upper lower₂ upper_measurable (by unfold lower₁; fun_prop)
    upper_measurable (by unfold lower₂; fun_prop)
    upper_law lower₁_law upper_law lower₂_law
    (fun z => (min_le_left _ _).trans_lt (strict_upper z))
    (fun z => (min_le_left _ _).trans_lt (strict_upper z))

end OMA.X_mo_261580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261580.main) := OMA.X_mo_261580.result
