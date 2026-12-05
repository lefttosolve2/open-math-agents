import OMAStatements.S_mo_271281
import Mathlib

open Set TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by
  intro A B _ _ _ f hf
  constructor
  · intro _
    exact NoetherianSpace.isCompact _
  · intro hc
    rw [noetherianSpace_iff_isCompact]
    intro s
    choose e he _ using hf
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x => (e x).source)
      (fun x => (e x).open_source) (fun x _ => mem_iUnion.2 ⟨x, he x⟩)
    have hpiece : ∀ x, IsCompact (s ∩ (e x).source) := by
      intro x
      have hsub : s ∩ (e x).source ⊆ (e x).source := inter_subset_right
      have hK : IsCompact ((e x) '' (s ∩ (e x).source)) := NoetherianSpace.isCompact _
      have hT : (e x) '' (s ∩ (e x).source) ⊆ (e x).target :=
        ((e x).toPartialEquiv.mapsTo.mono_left hsub).image_subset
      have := hK.image_of_continuousOn ((e x).continuousOn_symm.mono hT)
      have h2 : (e x).symm '' ((e x) '' (s ∩ (e x).source)) = s ∩ (e x).source :=
        (e x).toPartialEquiv.symm_image_image_of_subset_source hsub
      rwa [h2] at this
    have hs : s = ⋃ x ∈ t, (s ∩ (e x).source) := by
      ext a
      constructor
      · intro ha
        have := ht (mem_univ a)
        simp only [mem_iUnion] at this ⊢
        obtain ⟨x, hx, hax⟩ := this
        exact ⟨x, hx, ha, hax⟩
      · intro ha
        simp only [mem_iUnion] at ha
        obtain ⟨x, -, hax, -⟩ := ha
        exact hax
    rw [hs]
    exact t.isCompact_biUnion fun x _ => hpiece x
