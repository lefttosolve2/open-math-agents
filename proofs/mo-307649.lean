import OMAStatements.S_mo_307649

open OMA.S_mo_307649

open MeasureTheory TopologicalSpace

theorem sep_aux (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E] :
    ∃ gs : ℕ → WeakSpace ℝ E → ℝ, (∀ n, Continuous (gs n)) ∧
      ∀ ⦃x y : WeakSpace ℝ E⦄, x ≠ y → ∃ n, gs n x ≠ gs n y := by
  choose g hg1 hg2 using fun k : ℕ => exists_dual_vector'' ℝ (denseSeq E k)
  refine ⟨fun k x => g k ((toWeakSpace ℝ E).symm x), fun k => ?_, ?_⟩
  · exact WeakBilin.eval_continuous (topDualPairing ℝ E).flip (g k)
  · intro x y hxy
    by_contra hcon
    push Not at hcon
    have hne : (toWeakSpace ℝ E).symm x - (toWeakSpace ℝ E).symm y ≠ 0 := by
      intro h
      exact hxy ((toWeakSpace ℝ E).symm.injective (sub_eq_zero.mp h))
    set z := (toWeakSpace ℝ E).symm x - (toWeakSpace ℝ E).symm y with hz
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hne
    obtain ⟨k, hk⟩ := (denseRange_denseSeq E).exists_dist_lt z (half_pos hzpos)
    have h0 : g k z = 0 := by
      have := hcon k
      simp only [hz, map_sub]
      linarith
    have h1 : ‖denseSeq E k‖ = g k (denseSeq E k - z) := by
      rw [map_sub, h0, sub_zero, hg2]
      simp
    have h2 : g k (denseSeq E k - z) ≤ ‖denseSeq E k - z‖ :=
      by
      have h4 := (g k).le_opNorm (denseSeq E k - z)
      have h5 := mul_le_mul_of_nonneg_right (hg1 k) (norm_nonneg (denseSeq E k - z))
      rw [Real.norm_eq_abs] at h4
      linarith [le_abs_self (g k (denseSeq E k - z))]
    rw [dist_eq_norm, norm_sub_rev] at hk
    have h3 : ‖z‖ ≤ ‖denseSeq E k‖ + ‖denseSeq E k - z‖ := by
      calc ‖z‖ = ‖denseSeq E k - (denseSeq E k - z)‖ := by simp
        _ ≤ _ := norm_sub_le _ _
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_307649.main := by
  intro n Ω hΩ S hS
  haveI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have h1 : SecondCountableTopology (Lp ℝ 1 (volume.restrict Ω)) := by
    infer_instance
  have hsep : SeparableSpace (GraphData Ω) := by
    unfold GraphData L1
    infer_instance
  obtain ⟨gs, hc, hs⟩ := sep_aux (GraphData Ω)
  have : CompactSpace (closure S) := isCompact_iff_compactSpace.mp hS
  have hm : MetrizableSpace (closure S) :=
    Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
      (fun n (u : closure S) => gs n u.1.1) (fun n => (hc n).comp (continuous_subtype_val.comp continuous_subtype_val))
      (fun u v huv => hs (fun h => huv (Subtype.ext (Subtype.ext h))))
  exact (Topology.IsEmbedding.inclusion (subset_closure (s := S))).metrizableSpace
