import OMAStatements.S_mo_271281
import Mathlib

open Set TopologicalSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by
  intro A B _ _ _ f hf
  constructor
  · intro _
    exact NoetherianSpace.isCompact _
  · intro hc
    rw [TopologicalSpace.noetherianSpace_iff_isCompact]
    intro V
    choose e he _ using hf
    have key : ∀ x, IsCompact ((V : Set A) ∩ (e x).source) := by
      intro x
      have hK : IsCompact ((e x) '' ((V : Set A) ∩ (e x).source)) := NoetherianSpace.isCompact _
      have h2 : (e x).symm '' ((e x) '' ((V : Set A) ∩ (e x).source)) = (V : Set A) ∩ (e x).source :=
        (e x).symm_image_image_of_subset_source inter_subset_right
      rw [← h2]
      refine hK.image_of_continuousOn ((e x).continuousOn_symm.mono ?_)
      rw [← (e x).image_source_eq_target]
      exact image_mono inter_subset_right
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x => (e x).source)
      (fun x => (e x).open_source) (fun x _ => mem_iUnion.2 ⟨x, he x⟩)
    have hV : (V : Set A) = ⋃ x ∈ t, ((V : Set A) ∩ (e x).source) := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht (mem_univ y))
        exact mem_iUnion₂.2 ⟨i, hi, hy, hyi⟩
      · intro hy
        obtain ⟨i, _, hyV, _⟩ := mem_iUnion₂.1 hy
        exact hyV
    rw [hV]
    exact t.isCompact_biUnion (fun x _ => key x)
