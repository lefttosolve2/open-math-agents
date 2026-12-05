import OMAStatements.S_mo_140950

/-!
# Null sets in PDE (proof of OMA.S_mo_140950.main)
-/

namespace OMA.Proof_mo_140950

open MeasureTheory TopologicalSpace

private lemma exists_witness_of_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : V →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ v : V, ‖v‖ ≤ 1 ∧ ‖L‖ / 2 < ‖L v‖ := by
  by_contra h
  push Not at h
  have hnorm : ‖L‖ ≤ ‖L‖ / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      let w : V := (‖v‖⁻¹) • v
      have hw : ‖w‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvpos.le), inv_mul_cancel₀ hvpos.ne']
      have hLw : ‖L w‖ ≤ ‖L‖ / 2 := h w hw
      have hLsmul : L w = ‖v‖⁻¹ * L v := by
        simp [w, map_smul, smul_eq_mul]
      rw [hLsmul, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hvpos.le)] at hLw
      exact (inv_mul_le_iff₀ hvpos).1 hLw |>.trans_eq (mul_comm _ _)
  have hpos : 0 < ‖L‖ := norm_pos_iff.2 hL
  linarith

lemma main_proof : type_of% @OMA.S_mo_140950.main := by
  intro V _ _ T R μ hcond
  have : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩
  constructor
  · intro h
    have hpt : ∀ v₀ : V, ∀ᵐ t ∂μ, R t v₀ = 0 :=
      fun v₀ => h (fun _ => v₀) (memLp_const v₀)
    have hae : ∀ᵐ t ∂μ, R t = 0 := by
      rcases hcond with hsep | hmeas
      · obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense V
        have hD_ae : ∀ᵐ t ∂μ, ∀ v ∈ D, R t v = 0 := (ae_ball_iff hD_count).2 fun v _ => hpt v
        filter_upwards [hD_ae] with t ht
        ext v
        exact closure_minimal (fun x hx => ht x hx)
          (isClosed_eq (R t).continuous continuous_zero) (hD_dense v)
      · let R' : ℝ → (V →L[ℝ] ℝ) := hmeas.mk R
        have hR'_meas : StronglyMeasurable R' := hmeas.stronglyMeasurable_mk
        have hR_ae : R =ᵐ[μ] R' := hmeas.ae_eq_mk
        obtain ⟨D, hD_count, hD_sub⟩ := hR'_meas.isSeparable_range
        classical
        let pick : (V →L[ℝ] ℝ) → V := fun L =>
          if hL : L = 0 then 0 else Classical.choose (exists_witness_of_ne_zero hL)
        have hD_ae : ∀ᵐ t ∂μ, ∀ v ∈ pick '' D, R t v = 0 :=
          (ae_ball_iff (hD_count.image pick)).2 fun v _ => hpt v
        filter_upwards [hD_ae, hR_ae] with t ht hRt
        by_contra hRt_ne
        have hR't_ne : R' t ≠ 0 := by rwa [← hRt]
        have hr : 0 < ‖R' t‖ := norm_pos_iff.2 hR't_ne
        obtain ⟨L, hLD, hdist⟩ := Metric.mem_closure_iff.1 (hD_sub ⟨t, rfl⟩) (‖R' t‖ / 3) (by positivity)
        rw [dist_eq_norm] at hdist
        have hL_ge : 2 * ‖R' t‖ / 3 < ‖L‖ := by
          have htri : ‖R' t‖ ≤ ‖R' t - L‖ + ‖L‖ := by
            simpa using norm_add_le (R' t - L) L
          linarith
        have hL_ne : L ≠ 0 := norm_pos_iff.1 (by linarith)
        have hspec := Classical.choose_spec (exists_witness_of_ne_zero hL_ne)
        let v : V := pick L
        have hv_norm : ‖v‖ ≤ 1 := by
          simpa [v, pick, hL_ne] using hspec.1
        have hLv_gt : ‖L‖ / 2 < ‖L v‖ := by
          simpa [v, pick, hL_ne] using hspec.2
        have hRtv_zero : R' t v = 0 := by
          rw [← hRt]
          exact ht v ⟨L, hLD, rfl⟩
        have hLv_lt : ‖L v‖ < ‖R' t‖ / 3 := by
          have heq : L v = (L - R' t) v := by simp [hRtv_zero]
          calc
            ‖L v‖ = ‖(L - R' t) v‖ := by rw [heq]
            _ ≤ ‖L - R' t‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖L - R' t‖ * 1 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
            _ = ‖R' t - L‖ := by rw [mul_one, norm_sub_rev]
            _ < ‖R' t‖ / 3 := hdist
        linarith
    have hnull : μ {t | R t ≠ 0} = 0 := ae_iff.1 hae
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
    refine ⟨N, hN_meas, hN_zero, fun t ht v => ?_⟩
    have hRt : R t = 0 := by
      by_contra hne
      exact ht (hN_sub hne)
    simp [hRt]
  · rintro ⟨N, _, hN_zero, hzero⟩ v _
    have hsub : {t | ¬ R t (v t) = 0} ⊆ N := by
      intro t ht
      by_contra htn
      exact ht (hzero t htn (v t))
    exact ae_iff.2 (measure_mono_null hsub hN_zero)

end OMA.Proof_mo_140950

theorem OMA.solution : type_of% @OMA.S_mo_140950.main :=
  OMA.Proof_mo_140950.main_proof
