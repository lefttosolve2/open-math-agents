import OMAStatements.S_mo_419894
import Mathlib

open OMA.S_mo_419894 MeasureTheory in

theorem OMA.solution : type_of% @OMA.S_mo_419894.main := by
  intro ε hε
  have hrad_meas : Measurable radius := by
    unfold radius
    exact ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).sqrt
  have hker_meas : Measurable kernel := by
    unfold kernel
    exact measurable_fst.div (hrad_meas.pow_const 3)
  have hrad_sq : ∀ z : ℝ × ℝ, radius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
    fun z => Real.sq_sqrt (by positivity)
  have habs1 : ∀ z : ℝ × ℝ, |z.1| ≤ radius z :=
    fun z => Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2])
  have habs2 : ∀ z : ℝ × ℝ, |z.2| ≤ radius z :=
    fun z => Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])
  have hsym : ∀ z : ℝ × ℝ, radius (-z.1, z.2) = radius z := by
    intro z
    unfold radius
    simp
  refine ⟨fun R => ?_, ?_⟩
  · intro A
    have hA : A = {z | ε ≤ radius z ∧ radius z ≤ R} := rfl
    clear_value A
    subst hA
    have hAmeas : MeasurableSet {z : ℝ × ℝ | ε ≤ radius z ∧ radius z ≤ R} :=
      (measurableSet_le measurable_const hrad_meas).inter
        (measurableSet_le hrad_meas measurable_const)
    have hbound : ∀ z ∈ {z : ℝ × ℝ | ε ≤ radius z ∧ radius z ≤ R},
        ‖kernel z‖ ≤ 1 / ε ^ 2 := by
      rintro z ⟨hz1, hz2⟩
      have hr : 0 < radius z := lt_of_lt_of_le hε hz1
      have h1 := habs1 z
      have h2 : ε ^ 2 ≤ radius z ^ 2 := pow_le_pow_left₀ hε.le hz1 2
      unfold kernel
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hr 3),
        div_le_div_iff₀ (pow_pos hr 3) (pow_pos hε 2)]
      calc |z.1| * ε ^ 2 ≤ radius z * radius z ^ 2 := mul_le_mul h1 h2 (by positivity) hr.le
        _ = 1 * radius z ^ 3 := by ring
    have hfin : volume {z : ℝ × ℝ | ε ≤ radius z ∧ radius z ≤ R} ≠ ⊤ := by
      apply ne_of_lt
      refine lt_of_le_of_lt (measure_mono (t := Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ?_)
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top
      rintro z ⟨hz1, hz2⟩
      have h1 := abs_le.mp ((habs1 z).trans hz2)
      have h2 := abs_le.mp ((habs2 z).trans hz2)
      exact ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩
    have hint : IntegrableOn kernel {z : ℝ × ℝ | ε ≤ radius z ∧ radius z ≤ R} volume :=
      Measure.integrableOn_of_bounded hfin hker_meas.aestronglyMeasurable
        ((ae_restrict_iff' hAmeas).mpr (Filter.Eventually.of_forall hbound))
    refine ⟨hint, ?_⟩
    have hmp : MeasurePreserving (Prod.map (Neg.neg : ℝ → ℝ) (id : ℝ → ℝ))
        (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
    have hemb : MeasurableEmbedding (Prod.map (Neg.neg : ℝ → ℝ) (id : ℝ → ℝ)) :=
      ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
    have h1 := hmp.setIntegral_preimage_emb hemb kernel
      {z : ℝ × ℝ | ε ≤ radius z ∧ radius z ≤ R}
    have hpre : (Prod.map (Neg.neg : ℝ → ℝ) (id : ℝ → ℝ)) ⁻¹'
        {z : ℝ × ℝ | ε ≤ radius z ∧ radius z ≤ R}
        = {z : ℝ × ℝ | ε ≤ radius z ∧ radius z ≤ R} := by
      ext z
      show (ε ≤ radius (-z.1, z.2) ∧ radius (-z.1, z.2) ≤ R) ↔ (ε ≤ radius z ∧ radius z ≤ R)
      rw [hsym z]
    have hodd : ∀ z : ℝ × ℝ, kernel (Prod.map (Neg.neg : ℝ → ℝ) (id : ℝ → ℝ) z)
        = - kernel z := by
      intro z
      show (-z.1) / radius (-z.1, z.2) ^ 3 = -(z.1 / radius z ^ 3)
      rw [hsym z, neg_div]
    rw [hpre] at h1
    simp only [hodd] at h1
    rw [integral_neg] at h1
    linarith
  · intro hB
    have hSmeas : MeasurableSet {z : ℝ × ℝ | ε ≤ z.1 ∧ |z.2| ≤ z.1} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_fst)
    have hsub : {z : ℝ × ℝ | ε ≤ z.1 ∧ |z.2| ≤ z.1} ⊆ {z | ε ≤ radius z} := by
      rintro z ⟨h1, h2⟩
      exact h1.trans ((le_abs_self z.1).trans (habs1 z))
    have hS := hB.mono_set hsub
    have hlow : ∀ z ∈ {z : ℝ × ℝ | ε ≤ z.1 ∧ |z.2| ≤ z.1},
        ‖(1 / (8 * z.1 ^ 2) : ℝ)‖ ≤ kernel z := by
      rintro z ⟨h1, h2⟩
      have hz : 0 < z.1 := lt_of_lt_of_le hε h1
      have hr : 0 < radius z := lt_of_lt_of_le hz ((le_abs_self z.1).trans (habs1 z))
      have h3 : z.2 ^ 2 ≤ z.1 ^ 2 := by
        have h4 := abs_le.mp h2
        nlinarith
      have hr2 : radius z ≤ 2 * z.1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hr3 : radius z ^ 3 ≤ 8 * z.1 ^ 3 := by
        calc radius z ^ 3 ≤ (2 * z.1) ^ 3 := pow_le_pow_left₀ hr.le hr2 3
          _ = 8 * z.1 ^ 3 := by ring
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      unfold kernel
      rw [div_le_div_iff₀ (by positivity) (pow_pos hr 3)]
      nlinarith [hr3]
    have hgS : IntegrableOn (fun z : ℝ × ℝ => (1 / (8 * z.1 ^ 2) : ℝ))
        {z : ℝ × ℝ | ε ≤ z.1 ∧ |z.2| ≤ z.1} volume := by
      refine Integrable.mono' hS ?_ ?_
      · exact (measurable_const.div
          (measurable_const.mul (measurable_fst.pow_const 2))).aestronglyMeasurable
      · exact (ae_restrict_iff' hSmeas).mpr (Filter.Eventually.of_forall hlow)
    have hind : Integrable (({z : ℝ × ℝ | ε ≤ z.1 ∧ |z.2| ≤ z.1}).indicator
        (fun z : ℝ × ℝ => (1 / (8 * z.1 ^ 2) : ℝ)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (integrable_indicator_iff hSmeas).mpr hgS
    have hF := hind.integral_prod_left
    have hFeq : (fun x : ℝ => ∫ y : ℝ, ({z : ℝ × ℝ | ε ≤ z.1 ∧ |z.2| ≤ z.1}).indicator
        (fun z : ℝ × ℝ => (1 / (8 * z.1 ^ 2) : ℝ)) (x, y))
        = (Set.Ici ε).indicator (fun x : ℝ => (1/4) * x⁻¹) := by
      funext x
      by_cases hx : ε ≤ x
      · have hx0 : 0 < x := lt_of_lt_of_le hε hx
        rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx)]
        have e : (fun y : ℝ => ({z : ℝ × ℝ | ε ≤ z.1 ∧ |z.2| ≤ z.1}).indicator
            (fun z : ℝ × ℝ => (1 / (8 * z.1 ^ 2) : ℝ)) (x, y))
            = (Set.Icc (-x) x).indicator (fun _ : ℝ => (1 / (8 * x ^ 2) : ℝ)) := by
          funext y
          by_cases hy : |y| ≤ x
          · rw [Set.indicator_of_mem (show (x, y) ∈ {z : ℝ × ℝ | ε ≤ z.1 ∧ |z.2| ≤ z.1}
              from ⟨hx, hy⟩), Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp hy))]
          · rw [Set.indicator_of_notMem (show (x, y) ∉ {z : ℝ × ℝ | ε ≤ z.1 ∧ |z.2| ≤ z.1}
              from fun h => hy h.2),
              Set.indicator_of_notMem (fun h => hy (abs_le.mpr (Set.mem_Icc.mp h)))]
        rw [e, integral_indicator measurableSet_Icc, setIntegral_const,
          Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        field_simp
        ring
      · rw [Set.indicator_of_notMem (fun h => hx (Set.mem_Ici.mp h))]
        have e : (fun y : ℝ => ({z : ℝ × ℝ | ε ≤ z.1 ∧ |z.2| ≤ z.1}).indicator
            (fun z : ℝ × ℝ => (1 / (8 * z.1 ^ 2) : ℝ)) (x, y)) = fun _ => 0 := by
          funext y
          exact Set.indicator_of_notMem (fun h => hx h.1) _
        rw [e, integral_zero]
    rw [hFeq] at hF
    have hI : IntegrableOn (fun x : ℝ => (1/4) * x⁻¹) (Set.Ici ε) volume :=
      (integrable_indicator_iff measurableSet_Ici).mp hF
    have hI2 : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioi ε) volume := by
      have h4 := (hI.mono_set Set.Ioi_subset_Ici_self).const_mul 4
      exact IntegrableOn.congr_fun h4 (fun x _ => by ring) measurableSet_Ioi
    exact not_integrableOn_Ioi_inv hI2
