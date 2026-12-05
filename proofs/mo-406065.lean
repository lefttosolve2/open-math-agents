import OMAStatements.S_mo_406065
import Mathlib

/-!
Zorn's lemma downwards on the family of nonempty closed convex invariant subsets of C.
For a nonempty chain, the intersection is closed, convex, invariant and contained in C; it is
nonempty because the sets K ∩ closure (T '' C) form a directed family of nonempty compact sets
(T x ∈ K ∩ closure (T '' C) for any x ∈ K), and the closure of a totally bounded set in a complete
space is compact. The empty chain is bounded below by C itself.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_406065.main := by
  intro E _ _ _ C T hCne hCcl hCcv _ hTC hTB
  have hQ : IsCompact (closure (T '' C)) :=
    isCompact_iff_totallyBounded_isComplete.2 ⟨hTB.closure, isClosed_closure.isComplete⟩
  have hCmem : OMA.S_mo_406065.invariantMember C T C :=
    ⟨subset_refl C, hCne, hCcl, hCcv, hTC⟩
  obtain ⟨m, hm⟩ := zorn_superset {K | OMA.S_mo_406065.invariantMember C T K} (by
    intro c hcS hchain
    rcases c.eq_empty_or_nonempty with rfl | ⟨K₁, hK₁⟩
    · exact ⟨C, hCmem, fun s hs => absurd hs (notMem_empty s)⟩
    have hmem : ∀ K ∈ c, OMA.S_mo_406065.invariantMember C T K := fun K hK => hcS hK
    have hne : (⋂ K : c, (K : Set E) ∩ closure (T '' C)).Nonempty := by
      have : Nonempty c := ⟨⟨K₁, hK₁⟩⟩
      apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      · intro a b
        rcases hchain.total a.2 b.2 with h | h
        · exact ⟨a, subset_refl _, inter_subset_inter_left _ h⟩
        · exact ⟨b, inter_subset_inter_left _ h, subset_refl _⟩
      · intro K
        obtain ⟨h1, ⟨x, hx⟩, _, _, h5⟩ := hmem K.1 K.2
        exact ⟨T x, h5 hx, subset_closure (mem_image_of_mem T (h1 hx))⟩
      · intro K
        exact hQ.of_isClosed_subset ((hmem K.1 K.2).2.2.1.inter isClosed_closure)
          inter_subset_right
      · intro K
        exact (hmem K.1 K.2).2.2.1.inter isClosed_closure
    obtain ⟨x, hx⟩ := hne
    rw [mem_iInter] at hx
    refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hK₁).trans (hmem K₁ hK₁).1,
      ⟨x, mem_sInter.2 fun K hK => (hx ⟨K, hK⟩).1⟩,
      isClosed_sInter fun K hK => (hmem K hK).2.2.1,
      convex_sInter fun K hK => (hmem K hK).2.2.2.1,
      fun y hy => mem_sInter.2 fun K hK => (hmem K hK).2.2.2.2 (mem_sInter.1 hy K hK)⟩,
      fun s hs => sInter_subset_of_mem hs⟩)
  exact ⟨m, hm⟩
