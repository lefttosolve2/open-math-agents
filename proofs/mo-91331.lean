import OMAStatements.S_mo_91331

open Finset OMA.S_mo_91331

namespace MetricPacking

private def feasible {X : Type} (L : List (Finset X)) (s : Finset X)
    (P : Finset (Finset X)) : Prop :=
  (∀ a ∈ P, a ∈ L ∧ a ⊆ s) ∧ (P : Set (Finset X)).PairwiseDisjoint id

private theorem optimum {X : Type} [DecidableEq X] (L : List (Finset X)) (hn : L.Nodup)
    (s : Finset X) : IsGreatest {m : ℕ | ∃ P, P.card = m ∧ feasible L s P}
      (packingRec L s) := by
  classical
  induction L generalizing s with
  | nil =>
    refine ⟨⟨∅, rfl, by simp [feasible]⟩, ?_⟩
    rintro _ ⟨P,rfl,h⟩
    have hP : P = ∅ := eq_empty_iff_forall_notMem.mpr (fun a ha => by simpa using (h.1 a ha).1)
    simp [hP,packingRec]
  | cons a L ih =>
    obtain ⟨haL,hL⟩ := List.nodup_cons.mp hn
    have skip (P : Finset (Finset X)) (h : feasible L s P) : feasible (a :: L) s P :=
      ⟨fun t ht => ⟨List.mem_cons_of_mem _ (h.1 t ht).1,(h.1 t ht).2⟩,h.2⟩
    obtain ⟨⟨U,hU,u⟩,uMax⟩ := ih hL s
    by_cases has : a ⊆ s
    · rw [packingRec, if_pos has]
      obtain ⟨⟨V,hV,v⟩,vMax⟩ := ih hL (s \ a)
      have haV : a ∉ V := fun h => haL (v.1 a h).1
      have take : feasible (a :: L) s (insert a V) := by
        constructor
        · intro t ht
          rcases mem_insert.mp ht with rfl | ht
          · exact ⟨List.mem_cons_self,has⟩
          · exact ⟨List.mem_cons_of_mem _ (v.1 t ht).1, (v.1 t ht).2.trans sdiff_subset⟩
        · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simpa using haV)]
          refine ⟨v.2,?_⟩
          intro t ht
          apply Finset.disjoint_left.mpr
          intro x hx hy
          exact (mem_sdiff.mp ((v.1 t ht).2 hy)).2 hx
      constructor
      · rcases le_total (packingRec L s) (packingRec L (s \ a) + 1) with h | h
        · exact ⟨insert a V, by rw [max_eq_right h, card_insert_of_notMem haV,hV], take⟩
        · exact ⟨U,by rw [max_eq_left h,hU],skip U u⟩
      · rintro _ ⟨P,rfl,p⟩
        by_cases haP : a ∈ P
        · have rem : feasible L (s \ a) (P.erase a) := by
            constructor
            · intro t ht
              obtain ⟨hta,htP⟩ := mem_erase.mp ht
              have hp := p.1 t htP
              refine ⟨(List.mem_cons.mp hp.1).resolve_left hta, ?_⟩
              intro x hx
              exact mem_sdiff.mpr ⟨hp.2 hx, fun hxa =>
                Finset.disjoint_left.mp (p.2 htP haP hta) hx hxa⟩
            · exact p.2.subset (by exact_mod_cast erase_subset a P)
          have hsize := vMax (show (P.erase a).card ∈ _ from ⟨P.erase a,rfl,rem⟩)
          have he := card_erase_add_one haP
          exact le_max_of_le_right (by omega)
        · apply le_max_of_le_left
          apply uMax
          exact ⟨P,rfl,⟨fun t ht => ⟨(List.mem_cons.mp (p.1 t ht).1).resolve_left
            (fun e => haP (e ▸ ht)),(p.1 t ht).2⟩, p.2⟩⟩
    · rw [packingRec, if_neg has]
      refine ⟨⟨U,hU,skip U u⟩,?_⟩
      rintro _ ⟨P,rfl,p⟩
      apply uMax
      exact ⟨P,rfl,⟨fun t ht => ⟨(List.mem_cons.mp (p.1 t ht).1).resolve_left
        (fun e => has (e ▸ (p.1 t ht).2)),(p.1 t ht).2⟩, p.2⟩⟩

end MetricPacking

theorem OMA.solution : type_of% @OMA.S_mo_91331.main := by
  classical
  intro X _ _ _ k α _ _ b _
  let F := candidates (X := X) k α b
  have h := MetricPacking.optimum F.toList F.nodup_toList (Finset.univ : Finset X)
  simpa [MetricPacking.feasible, F, candidates] using h
