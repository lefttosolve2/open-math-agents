import OMAStatements.S_mo_139918

open OMA.S_mo_139918

theorem OMA.solution : type_of% @OMA.S_mo_139918.main := by
  classical
  intro X _ R S B hrefl hsym hp hB hlt
  have hcard : ∀ U : Finset X, (∀ u ∈ U, (forbidden R u).card ≤ B) →
      (U.biUnion (forbidden R)).card ≤ U.card * B := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert u U hU ih =>
      intro hbound
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hU, Nat.add_mul, Nat.one_mul]
      have hu := hbound u (Finset.mem_insert_self u U)
      have hrest := ih (fun v hv => hbound v (Finset.mem_insert_of_mem hv))
      exact (Finset.card_union_le _ _).trans (by omega)
  have hone : ∃ a : X, a ∉ S.biUnion (forbidden R) := by
    by_contra! hall
    have hsub : (Finset.univ : Finset X) ⊆ S.biUnion (forbidden R) := fun a _ => hall a
    have hfull := Finset.card_le_card hsub
    rw [Finset.card_univ] at hfull
    exact (not_le_of_gt hlt) (hfull.trans (hcard S hB))
  obtain ⟨a, ha⟩ := hone
  have havoid : ∀ u ∈ S, ¬ R u a := by
    intro u hu hua
    exact ha (Finset.mem_biUnion.mpr ⟨u, hu, by
      unfold forbidden
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua⟩⟩)
  have haS : a ∉ S := fun h => havoid a h (hrefl a)
  refine ⟨insert a S, fun _ h => Finset.mem_insert_of_mem h, ?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with hua | hu
    · rcases Finset.mem_insert.mp hv with hva | hv
      · exact False.elim (huv (hua.trans hva.symm))
      · rw [hua]
        exact fun hav => havoid v hv (hsym a v hav)
    · rcases Finset.mem_insert.mp hv with hva | hv
      · rw [hva]
        exact havoid u hu
      · exact hp u hu v hv huv
  · rw [Finset.card_insert_of_notMem haS]
    exact Nat.lt_succ_self _
