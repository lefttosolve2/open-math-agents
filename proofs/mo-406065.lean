import OMAStatements.S_mo_406065
import Mathlib

open Set
open OMA.S_mo_406065

theorem OMA.solution : type_of% @OMA.S_mo_406065.main := by
  intro E _ _ _ C T hCne hCcl hCconv hTc hTm hTB
  have hC : invariantMember C T C := ⟨subset_rfl, hCne, hCcl, hCconv, hTm⟩
  have H : ∀ c ⊆ {K | invariantMember C T K}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ {K | invariantMember C T K}, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hchain hcne

    have hsub : ∀ K ∈ c, closure (T '' K) ⊆ K := by
      intro K hK
      exact closure_minimal (image_subset_iff.2 (hcS hK).2.2.2.2) (hcS hK).2.2.1
    have hcomp : ∀ K ∈ c, IsCompact (closure (T '' K)) := by
      intro K hK
      exact (hTB.subset (image_mono (hcS hK).1)).closure.isCompact_of_isClosed isClosed_closure
    have hne : (⋂ K : c, closure (T '' (K : Set E))).Nonempty := by
      haveI : Nonempty c := hcne.to_subtype
      apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      · intro K1 K2
        rcases hchain.total K1.2 K2.2 with h | h
        · exact ⟨K1, le_rfl, fun x hx => closure_mono (image_mono h) hx⟩
        · exact ⟨K2, fun x hx => closure_mono (image_mono h) hx, le_rfl⟩
      · intro K
        exact ((hcS K.2).2.1.image T).mono subset_closure |>.elim fun x hx => ⟨x, hx⟩
      · intro K; exact hcomp K K.2
      · intro K; exact isClosed_closure
    obtain ⟨K0, hK0⟩ := hcne
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun K hK => sInter_subset_of_mem hK⟩
    · exact (sInter_subset_of_mem hK0).trans (hcS hK0).1
    · obtain ⟨x, hx⟩ := hne
      refine ⟨x, fun K hK => ?_⟩
      exact hsub K hK (mem_iInter.1 hx ⟨K, hK⟩)
    · exact isClosed_sInter fun K hK => (hcS hK).2.2.1
    · exact convex_sInter fun K hK => (hcS hK).2.2.2.1
    · intro x hx K hK
      exact (hcS hK).2.2.2.2 (hx K hK)

  obtain ⟨m, -, hm⟩ := zorn_superset_nonempty (invariantMember C T) H C hC
  exact ⟨m, hm⟩
