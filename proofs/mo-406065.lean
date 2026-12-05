import OMAStatements.S_mo_406065
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406065.main := by
  intro E _ _ _ C T hCne hCcl hCconv _ hCmap hTB
  have key : ∃ m, Minimal (· ∈ {K : Set E | OMA.S_mo_406065.invariantMember C T K}) m := by
    apply zorn_superset
    intro c hcS hchain
    rcases c.eq_empty_or_nonempty with hce | hcne
    · refine ⟨C, ⟨subset_rfl, hCne, hCcl, hCconv, hCmap⟩, ?_⟩
      intro s hs
      rw [hce] at hs
      exact absurd hs (Set.notMem_empty s)
    · have hmem : ∀ K ∈ c, OMA.S_mo_406065.invariantMember C T K := fun K hK => hcS hK
      refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun s hs => Set.sInter_subset_of_mem hs⟩
      · obtain ⟨K0, hK0⟩ := hcne
        exact (Set.sInter_subset_of_mem hK0).trans (hmem K0 hK0).1
      · haveI : Nonempty ↥c := hcne.to_subtype
        have hne : (⋂ K : ↥c, closure (convexHull ℝ (T '' (K : Set E)))).Nonempty := by
          apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          · intro K K'
            rcases hchain.total K.2 K'.2 with h | h
            · exact ⟨K, subset_rfl, closure_mono (convexHull_mono (Set.image_mono h))⟩
            · exact ⟨K', closure_mono (convexHull_mono (Set.image_mono h)), subset_rfl⟩
          · intro K
            obtain ⟨x, hx⟩ := (hmem K.1 K.2).2.1
            exact ⟨T x, subset_closure (subset_convexHull ℝ _ (Set.mem_image_of_mem T hx))⟩
          · intro K
            have h1 : TotallyBounded (T '' (K : Set E)) :=
              hTB.subset (Set.image_mono (hmem K.1 K.2).1)
            exact (h1.convexHull.closure).isCompact_of_isClosed isClosed_closure
          · intro K
            exact isClosed_closure
        obtain ⟨x, hx⟩ := hne
        refine ⟨x, ?_⟩
        rw [Set.mem_sInter]
        intro K hK
        have hx' := Set.mem_iInter.mp hx ⟨K, hK⟩
        have hKm := hmem K hK
        exact closure_minimal (convexHull_min hKm.2.2.2.2.image_subset hKm.2.2.2.1) hKm.2.2.1 hx'
      · exact isClosed_sInter fun K hK => (hmem K hK).2.2.1
      · exact convex_sInter fun K hK => (hmem K hK).2.2.2.1
      · intro x hx
        rw [Set.mem_sInter] at hx ⊢
        intro K hK
        exact (hmem K hK).2.2.2.2 (hx K hK)
  obtain ⟨m, hm⟩ := key
  exact ⟨m, hm⟩
