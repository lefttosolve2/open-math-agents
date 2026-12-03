import OMAStatements.S_mo_123067

open Set Bornology MeasurableSpace
open scoped MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_123067.main := by
  intro X _ s
  classical
  let P (A : Set X) := ∃ u : ℕ → Set X, (∀ i, IsBounded (u i)) ∧ A = ⋃ i, u i
  change MeasurableSet[generateFrom {t | IsBounded t}] s ↔ P s ∨ P sᶜ
  have hbasic (A : Set X) (h : IsBounded A) : P A :=
    ⟨fun _ => A, fun _ => h, (iUnion_const A).symm⟩
  have hmono {A B : Set X} (h : A ⊆ B) : P B → P A := by
    rintro ⟨u,hu,rfl⟩
    refine ⟨fun i => A ∩ u i, fun i => (hu i).subset inter_subset_right, ?_⟩
    rw [← inter_iUnion, inter_eq_left.mpr h]
  have hmeas (A : Set X) : P A → MeasurableSet[generateFrom {t | IsBounded t}] A := by
    rintro ⟨u,hu,rfl⟩
    exact MeasurableSet.iUnion fun i => measurableSet_generateFrom (hu i)
  constructor
  · apply generateFrom_induction _ (fun A _ => P A ∨ P Aᶜ)
    · intro A hA _
      exact Or.inl (hbasic _ hA)
    · exact Or.inl (hbasic _ isBounded_empty)
    · intro A _ h
      simpa only [compl_compl] using h.symm
    · intro u _ hu
      by_cases h : ∃ i, P (u i)ᶜ
      · obtain ⟨i,hi⟩ := h
        exact Or.inr (hmono (compl_subset_compl.mpr (subset_iUnion u i)) hi)
      · have hp (i : ℕ) := (hu i).resolve_right (fun hi => h ⟨i,hi⟩)
        choose v hv hV using hp
        left
        refine ⟨fun n => v n.unpair.1 n.unpair.2, fun n => hv _ _, ?_⟩
        ext x
        simp_rw [mem_iUnion, hV, mem_iUnion]
        constructor
        · rintro ⟨i,j,hij⟩
          exact ⟨Nat.pair i j, by simpa only [Nat.unpair_pair] using hij⟩
        · rintro ⟨n,hn⟩
          exact ⟨n.unpair.1,n.unpair.2,hn⟩
  · rintro (h | h)
    · exact hmeas _ h
    · simpa using (hmeas _ h).compl
