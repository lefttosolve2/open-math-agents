import OMAStatements.S_mo_266221

open MeasureTheory ProbabilityTheory Set OMA.S_mo_266221
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_266221.main := by
  have : IsProbabilityMeasure sample := by unfold sample; infer_instance
  constructor
  · intro i
    cases i
    · rfl
    · change sample.map (Real.exp ∘ fun z : ℝ × ℝ => 2 * z.1) =
        sample.map (Real.exp ∘ fun z : ℝ × ℝ => z.1 + z.2)
      rw [← Measure.map_map Real.measurable_exp (by fun_prop),
        ← Measure.map_map Real.measurable_exp (by fun_prop)]
      have hscale : sample.map (fun z : ℝ × ℝ => 2 * z.1) = gaussianReal 0 4 := by
        change sample.map ((fun x : ℝ => 2 * x) ∘ Prod.fst) = _
        rw [← Measure.map_map (by fun_prop) measurable_fst]
        rw [sample, Measure.map_fst_prod, measure_univ, one_smul, gaussianReal_map_const_mul]
        congr 1 <;> norm_num
        apply NNReal.eq
        norm_num
      have hadd : sample.map (fun z : ℝ × ℝ => z.1 + z.2) = gaussianReal 0 4 := by
        have hh := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := 1) (v₂ := 3)
        rw [show (1 + 3 : ℝ≥0) = 4 by norm_num] at hh
        simpa [sample, Measure.conv] using hh
      rw [hscale, hadd]
  · let h : C(ℝ, ℝ) := ⟨fun s => min 1 (max 0 (s - 1)), by fun_prop⟩
    have hbounds (s : ℝ) : 0 ≤ h s ∧ h s ≤ 1 :=
      ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
    have hzero (z : ℝ) : h (Real.exp z) = 0 ↔ z ≤ 0 := by
      by_cases hz : z ≤ 0
      · change min 1 (max 0 (Real.exp z - 1)) = 0 ↔ z ≤ 0
        simp [hz]
      · have h₁ := Real.one_lt_exp_iff.mpr (lt_of_not_ge hz)
        have hp : 0 < h (Real.exp z) :=
          lt_min zero_lt_one ((sub_pos.mpr h₁).trans_le (le_max_right ..))
        simp [hz, hp.ne']
    refine ⟨h, hbounds, ?_⟩
    let S : Set (ℝ × ℝ) := {z | z.1 ≤ 0 ∧ z.1 + z.2 ≤ 0}
    let T : Set (ℝ × ℝ) := {z | z.1 ≤ 0}
    let R : Set (ℝ × ℝ) := Icc (-1 : ℝ) 0 ×ˢ Icc (2 : ℝ) 3
    have hS : (fun z => h (monitored false z) + h (monitored true z)) ⁻¹' {0} = S := by
      ext z
      change h (Real.exp z.1) + h (Real.exp (z.1 + z.2)) = 0 ↔ _
      rw [add_eq_zero_iff_of_nonneg (hbounds _).1 (hbounds _).1, hzero, hzero]
      rfl
    have hT : (fun z => h (coupled false z) + h (coupled true z)) ⁻¹' {0} = T := by
      ext z
      change h (Real.exp z.1) + h (Real.exp (2 * z.1)) = 0 ↔ z.1 ≤ 0
      rw [add_eq_zero_iff_of_nonneg (hbounds _).1 (hbounds _).1, hzero, hzero]
      constructor
      · exact And.left
      · intro hz
        exact ⟨hz, by linarith⟩
    have hmR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    have hpR : 0 < sample R := by
      rw [sample, Measure.prod_prod]
      apply ENNReal.mul_pos
      · intro hz
        have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) (by norm_num) hz
        rw [Real.volume_Icc] at hv
        norm_num at hv
      · intro hz
        have hv := gaussianReal_absolutelyContinuous' 0 (v := 3) (by norm_num) hz
        rw [Real.volume_Icc] at hv
        norm_num at hv
    have hd : Disjoint S R := by
      refine Set.disjoint_left.mpr fun z hz hr => ?_
      exact (not_lt_of_ge hz.2) (by linarith [hr.1.1, hr.2.1])
    have hsub : S ∪ R ⊆ T := by
      rintro z (hz | hz)
      · exact hz.1
      · exact hz.1.2
    have hmass : sample S < sample T := by
      have hu := measure_mono (μ := sample) hsub
      rw [measure_union hd hmR] at hu
      exact ((ENNReal.lt_add_right (measure_ne_top sample S) hpR.ne')).trans_le hu
    intro he
    have hmeasure := congrArg (fun ν : Measure ℝ => ν {0}) he
    have hm1 : Measurable (fun z => h (coupled false z) + h (coupled true z)) := by
      unfold coupled
      simp only [Bool.false_eq_true, if_false, if_true]
      exact (h.continuous.measurable.comp (by fun_prop)).add
        (h.continuous.measurable.comp (by fun_prop))
    have hm2 : Measurable (fun z => h (monitored false z) + h (monitored true z)) := by
      unfold monitored
      simp only [Bool.false_eq_true, if_false, if_true]
      exact (h.continuous.measurable.comp (by fun_prop)).add
        (h.continuous.measurable.comp (by fun_prop))
    rw [Measure.map_apply hm1 (measurableSet_singleton _),
      Measure.map_apply hm2 (measurableSet_singleton _), hT, hS] at hmeasure
    exact hmass.ne hmeasure.symm
