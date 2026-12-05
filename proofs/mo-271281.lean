import OMAStatements.S_mo_271281
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by
  intro A B _ _ _ f hf
  constructor
  · intro h
    exact TopologicalSpace.NoetherianSpace.isCompact _
  · intro hc
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict] at hf
    choose U hU hemb using hf
    have hN : ∀ x, TopologicalSpace.NoetherianSpace (U x) :=
      fun x => (hemb x).isInducing.noetherianSpace
    obtain ⟨t, -, ht⟩ := hc.elim_nhds_subcover U (fun x _ => hU x)
    rw [TopologicalSpace.noetherianSpace_iff_isCompact]
    intro s
    have hs : s = ⋃ x ∈ t, (s ∩ U x) := by
      rw [← Set.inter_iUnion₂]
      exact (Set.inter_eq_left.mpr ((Set.subset_univ s).trans ht)).symm
    rw [hs]
    exact t.isCompact_biUnion fun x _ =>
      (TopologicalSpace.noetherianSpace_set_iff (U x)).mp (hN x) _ Set.inter_subset_right
