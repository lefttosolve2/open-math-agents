import OMAStatements.S_mo_307649
import Mathlib

namespace OMA.P307649

open TopologicalSpace

theorem sep (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E] :
    ∃ gs : ℕ → WeakSpace ℝ E → ℝ, (∀ n, Continuous (gs n)) ∧
      ∀ ⦃x y⦄, x ≠ y → ∃ n, gs n x ≠ gs n y := by
  choose g hg1 hg2 using fun k : ℕ => exists_dual_vector'' ℝ (denseSeq E k)
  refine ⟨fun k x => g k ((toWeakSpace ℝ E).symm x), fun k => ?_, ?_⟩
  · exact WeakBilin.eval_continuous (topDualPairing ℝ E).flip (g k)
  · intro x y hxy
    by_contra hcon
    push Not at hcon
    set u : E := (toWeakSpace ℝ E).symm x - (toWeakSpace ℝ E).symm y with hu
    have hune : u ≠ 0 := by
      intro h
      apply hxy
      have := sub_eq_zero.mp h
      exact (toWeakSpace ℝ E).symm.injective this
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hune
    obtain ⟨k, hk⟩ := (denseRange_denseSeq E).exists_dist_lt u (show 0 < ‖u‖ / 3 by positivity)
    have h0 : g k u = 0 := by
      rw [hu, map_sub]; exact sub_eq_zero.mpr (hcon k)
    have h1 : ‖denseSeq E k‖ = g k (denseSeq E k - u) := by
      rw [map_sub, h0, sub_zero]
      have := hg2 k
      exact_mod_cast this.symm
    have h2 : ‖g k (denseSeq E k - u)‖ ≤ 1 * ‖denseSeq E k - u‖ :=
      (g k).le_of_opNorm_le (hg1 k) _
    rw [dist_eq_norm] at hk
    have h3 : ‖u‖ ≤ ‖u - denseSeq E k‖ + ‖denseSeq E k‖ := by
      have := norm_add_le (u - denseSeq E k) (denseSeq E k)
      simpa using this
    rw [norm_sub_rev] at h2
    rw [← h1] at h2
    have h4 := abs_le.mp (Real.norm_eq_abs _ ▸ h2)
    linarith [h4.2]

theorem metr (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E]
    (K : Set (WeakSpace ℝ E)) (hK : IsCompact K) : MetrizableSpace K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨gs, gs_cont, gs_sep⟩ := sep E
  exact Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
    (fun n k ↦ gs n k) (fun n ↦ (gs_cont n).comp continuous_subtype_val)
    fun x y hxy ↦ gs_sep <| Subtype.val_injective.ne hxy

end OMA.P307649

theorem OMA.solution : type_of% @OMA.S_mo_307649.main := by
  intro n Ω _ S hS
  have i1 : MeasureTheory.IsSeparable (MeasureTheory.volume.restrict Ω) := inferInstance
  have f1 : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have i2 : SecondCountableTopology (OMA.S_mo_307649.LOne Ω) := inferInstance
  have i3 : SecondCountableTopology (OMA.S_mo_307649.LOne Ω × (Fin n → OMA.S_mo_307649.LOne Ω)) :=
    inferInstance
  have i4 : SecondCountableTopology (OMA.S_mo_307649.W11 Ω) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have i5 : TopologicalSpace.SeparableSpace (OMA.S_mo_307649.W11 Ω) := inferInstance
  have h := OMA.P307649.metr (OMA.S_mo_307649.W11 Ω) (closure S) hS
  exact (Topology.IsEmbedding.inclusion (subset_closure (s := S))).metrizableSpace
