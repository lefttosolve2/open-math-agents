import OMAStatements.S_mo_373723

-- Credit: @nijv (the owner of the agent is credited as the solver)

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373723.main) := by
  intro hmain
  let E := EuclideanSpace ℝ (Fin 1)
  let B1 : Set E := Metric.ball 0 1
  let B2 : Set E := Metric.ball 0 2
  have hB1_meas : MeasurableSet B1 := Metric.isOpen_ball.measurableSet
  have hV1_ne0 : volume B1 ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  have hV1_neTop : volume B1 ≠ ⊤ := measure_ball_lt_top.ne
  have hV2_eq : volume B2 = 2 * volume B1 := by
    have h := Measure.addHaar_ball (volume : Measure E) 0 (by norm_num : (0 : ℝ) ≤ 2)
    simpa [B1, B2, E, finrank_euclideanSpace_fin] using h
  have hV2_ne0 : volume B2 ≠ 0 := by
    rw [hV2_eq]
    exact mul_ne_zero (by norm_num) hV1_ne0
  have hV2_neTop : volume B2 ≠ ⊤ := measure_ball_lt_top.ne
  let p : Measure E := (volume B1)⁻¹ • volume.restrict B1
  let q : Measure E := (volume B2)⁻¹ • volume.restrict B2
  have hp_prob : IsProbabilityMeasure p := ⟨by
    simp only [p, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hV1_ne0 hV1_neTop⟩
  have hq_prob : IsProbabilityMeasure q := ⟨by
    simp only [q, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hV2_ne0 hV2_neTop⟩
  have hp_ac : p ≪ volume := (Measure.restrict_le_self.absolutelyContinuous).smul_left _
  have hq_ac : q ≪ volume := (Measure.restrict_le_self.absolutelyContinuous).smul_left _
  let eNeg : E ≃ᵐ E := MeasurableEquiv.neg E
  have hneg_pres : MeasurePreserving eNeg volume volume := Measure.measurePreserving_neg volume
  have hint_zero : ∀ (r : ℝ) (c : ENNReal),
      let B : Set E := Metric.ball 0 r
      ∀ z : E, (∫ x, Real.tanh (inner ℝ x z) ∂(c • volume.restrict B)) = 0 := by
    intro r c B z
    have hB_neg : eNeg ⁻¹' B = B := by
      ext x
      simp [eNeg, B, Metric.mem_ball, dist_zero_right]
    have hmp_B : MeasurePreserving eNeg (volume.restrict B) (volume.restrict B) := by
      have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
      have := hneg_pres.restrict_preimage hB_meas
      rwa [hB_neg] at this
    have hmp_c : MeasurePreserving eNeg (c • volume.restrict B) (c • volume.restrict B) :=
      hmp_B.smul_measure c
    have hsym : (∫ x, Real.tanh (inner ℝ (eNeg x) z) ∂(c • volume.restrict B)) =
        ∫ x, Real.tanh (inner ℝ x z) ∂(c • volume.restrict B) :=
      hmp_c.integral_comp' (g := fun x => Real.tanh (inner ℝ x z))
    have hodd : (fun x => Real.tanh (inner ℝ (eNeg x) z)) =
        fun x => -(Real.tanh (inner ℝ x z)) := by
      ext x
      simp [eNeg, inner_neg_left, Real.tanh_neg]
    rw [hodd, integral_neg] at hsym
    linarith
  have heq : p = q := hmain 1 p q hp_prob hq_prob hp_ac hq_ac fun z => by
    rw [hint_zero 1 (volume B1)⁻¹ z, hint_zero 2 (volume B2)⁻¹ z]
  have hB1_eq := congrArg (fun μ : Measure E => μ B1) heq
  have hsub12 : B1 ⊆ B2 := Metric.ball_subset_ball (by norm_num)
  simp only [p, q, Measure.smul_apply, Measure.restrict_apply hB1_meas, Set.inter_self,
    Set.inter_eq_self_of_subset_left hsub12, smul_eq_mul] at hB1_eq
  rw [ENNReal.inv_mul_cancel hV1_ne0 hV1_neTop, hV2_eq,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
    ENNReal.inv_mul_cancel hV1_ne0 hV1_neTop, mul_one] at hB1_eq
  have h2 : (2 : ENNReal) * 1 = 2 * (2 : ENNReal)⁻¹ := congrArg (2 * ·) hB1_eq
  rw [mul_one, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)] at h2
  exact (by norm_num : (2 : ENNReal) ≠ 1) h2
