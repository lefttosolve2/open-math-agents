import OMAStatements.S_mo_140950

open MeasureTheory Set TopologicalSpace

private lemma detect {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) :
    ∃ v : V, ‖v‖ ≤ 1 ∧ ‖L‖ / 2 ≤ ‖L v‖ := by
  by_cases hL : L = 0
  · exact ⟨0, by simp, by simp [hL]⟩
  by_contra! h
  have hb : ‖L‖ ≤ ‖L‖ / 2 := L.opNorm_le_bound (by positivity)
    (fun v => by
      by_cases hz : v = 0
      · simp [hz]
      · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hz
        have hh : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
          exact le_of_eq (inv_mul_cancel₀ hn.ne')
        have ht := (h _ hh).le
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)] at ht
        have hh' := mul_le_mul_of_nonneg_right ht hn.le
        rw [mul_comm ‖v‖⁻¹, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one] at hh'
        exact hh')
  have hp : 0 < ‖L‖ := norm_pos_iff.mpr hL
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_140950.main := by
  intro V _ _ T R
  dsimp
  let μ := volume.restrict (Icc (0 : ℝ) T)
  change (SeparableSpace V ∨ AEStronglyMeasurable R μ) → _
  haveI : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc.measure_lt_top (μ := volume))⟩
  intro hcase
  constructor
  · intro h
    have ht (a : V) : ∀ᵐ t ∂μ, R t a = 0 :=
      h (fun _ => a) (memLp_const a)
    have hzero : ∀ᵐ t ∂μ, ∀ v : V, R t v = 0 := by
      rcases hcase with hsep | hm
      · filter_upwards [ae_all_iff.mpr (fun n => ht (denseSeq V n))] with t ht
        have hc : IsClosed {v : V | R t v = 0} :=
          isClosed_eq (R t).continuous continuous_const
        have hsub : range (denseSeq V) ⊆ {v : V | R t v = 0} := by
          rintro _ ⟨n, rfl⟩
          exact ht n
        intro v
        exact hc.closure_subset_iff.mpr hsub (denseRange_denseSeq V v)
      · let Q := hm.mk R
        let S := range Q ∪ {0}
        haveI : SeparableSpace S := hm.stronglyMeasurable_mk.separableSpace_range_union_singleton
        haveI : Nonempty S := ⟨⟨0, Or.inr rfl⟩⟩
        let L (n : ℕ) : V →L[ℝ] ℝ := (denseSeq S n).val
        choose v hv hvL using (fun n => detect (L n))
        filter_upwards [ae_all_iff.mpr (fun n => ht (v n)), hm.ae_eq_mk] with t htest hrep
        have hq : Q t ∈ S := Or.inl ⟨t, rfl⟩
        have hR : R t = 0 := by
          by_contra hn
          let ε := ‖R t‖ / 4
          have hε : 0 < ε := div_pos (norm_pos_iff.mpr hn) (by norm_num)
          obtain ⟨n, hnclose⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq S)
            ⟨Q t, hq⟩ ε hε
          have hd : ‖L n - R t‖ < ε := by
            rw [hrep]
            change dist (Q t) (L n) < ε at hnclose
            rwa [← dist_eq_norm, dist_comm]
          have htri' : ‖R t‖ ≤ ‖L n - R t‖ + ‖L n‖ := by
            calc
              ‖R t‖ = ‖(R t - L n) + L n‖ := by rw [sub_add_cancel]
              _ ≤ ‖L n - R t‖ + ‖L n‖ := by
                rw [norm_sub_rev (L n) (R t)]
                exact norm_add_le _ _
          have he : ‖L n (v n)‖ ≤ ‖L n - R t‖ := by
            have hh := (L n - R t).le_opNorm (v n)
            simp only [ContinuousLinearMap.sub_apply, htest n, sub_zero] at hh
            exact hh.trans (mul_le_of_le_one_right (norm_nonneg _) (hv n))
          dsimp [ε] at hd
          linarith only [hvL n, hd, htri', he, norm_nonneg (R t)]
        simp [hR]
    obtain ⟨N, hN, hm, hμ⟩ := exists_measurable_superset_of_null (ae_iff.mp hzero)
    exact ⟨N, hm, hμ, fun t ht => not_not.mp fun hn => ht (hN hn)⟩
  · rintro ⟨N, _, hN, hR⟩ v _
    filter_upwards [compl_mem_ae_iff.mpr hN] with t ht
    exact hR t ht (v t)
