import OMAStatements.S_mo_406065
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_406065.main := by
  intro E _ _ _ C T hCne hCcl hCcv _hTc hTC hTB
  have hLc : IsCompact (closure (T '' C)) := hTB.closure.isCompact_of_isClosed isClosed_closure
  suffices H : ∀ c ⊆ {K | OMA.S_mo_406065.invariantMember C T K}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ lb ∈ {K | OMA.S_mo_406065.invariantMember C T K}, ∀ s ∈ c, lb ⊆ s by
    obtain ⟨m, -, hm⟩ := zorn_superset_nonempty _ H C ⟨subset_rfl, hCne, hCcl, hCcv, hTC⟩
    exact ⟨m, hm⟩
  intro c hcS hch hcne
  refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun s hs => sInter_subset_of_mem hs⟩
  · obtain ⟨K, hK⟩ := hcne
    exact (sInter_subset_of_mem hK).trans (hcS hK).1
  · have : Nonempty c := hcne.to_subtype
    have h := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun K : c => K.1 ∩ closure (T '' C)) ?_ ?_ ?_ ?_
    · obtain ⟨y, hy⟩ := h
      refine ⟨y, mem_sInter.mpr fun K hK => ?_⟩
      exact (mem_iInter.mp hy ⟨K, hK⟩).1
    · intro i j
      rcases hch.total i.2 j.2 with hij | hji
      · exact ⟨i, subset_rfl, inter_subset_inter_left _ hij⟩
      · exact ⟨j, inter_subset_inter_left _ hji, subset_rfl⟩
    · intro K
      obtain ⟨hKC, ⟨x, hx⟩, -, -, hKT⟩ := hcS K.2
      exact ⟨T x, hKT hx, subset_closure (mem_image_of_mem T (hKC hx))⟩
    · intro K
      exact hLc.inter_left (hcS K.2).2.2.1
    · intro K
      exact (hcS K.2).2.2.1.inter isClosed_closure
  · exact isClosed_sInter fun K hK => (hcS hK).2.2.1
  · exact convex_sInter fun K hK => (hcS hK).2.2.2.1
  · intro x hx
    rw [mem_sInter] at hx ⊢
    intro K hK
    exact (hcS hK).2.2.2.2 (hx K hK)
