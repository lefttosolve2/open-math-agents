import OMAStatements.S_mo_123067

open Set

theorem OMA.solution : type_of% @OMA.S_mo_123067.main := by
  intro X _ s
  let m := MeasurableSpace.generateFrom {t : Set X | Bornology.IsBounded t}
  let covered (t : Set X) :=
    ∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ t = ⋃ i, u i
  have single (t : Set X) (ht : Bornology.IsBounded t) : covered t :=
    ⟨fun _ => t, fun _ => ht, (iUnion_const t : (⋃ _ : ℕ, t) = t).symm⟩
  have mono {a b : Set X} (hab : a ⊆ b) : covered b → covered a := by
    rintro ⟨u, hu, rfl⟩
    refine ⟨fun i => a ∩ u i, fun i => (hu i).subset inter_subset_right, ?_⟩
    rw [← inter_iUnion, inter_eq_left.mpr hab]
  have union (u : ℕ → Set X) (hu : ∀ i, covered (u i)) : covered (⋃ i, u i) := by
    choose v hv he using hu
    let e := Nat.pairEquiv
    refine ⟨fun n => v (e.symm n).1 (e.symm n).2, fun n => hv _ _, ?_⟩
    ext x
    simp only [mem_iUnion, he]
    exact ⟨fun ⟨i, j, hx⟩ => ⟨e (i, j), by simpa using hx⟩,
      fun ⟨n, hx⟩ => ⟨(e.symm n).1, (e.symm n).2, hx⟩⟩
  let M : MeasurableSpace X :=
    { MeasurableSet' := fun t => covered t ∨ covered tᶜ
      measurableSet_empty := Or.inl (single ∅ (by simp))
      measurableSet_compl := by
        intro t ht
        change covered tᶜ ∨ covered (tᶜ)ᶜ
        simpa only [compl_compl] using ht.symm
      measurableSet_iUnion := by
        intro u hu
        change covered (⋃ i, u i) ∨ covered (⋃ i, u i)ᶜ
        by_cases h : ∀ i, covered (u i)
        · exact Or.inl (union u h)
        · push Not at h
          obtain ⟨i, hi⟩ := h
          exact Or.inr (mono (compl_subset_compl.mpr (subset_iUnion u i))
            ((hu i).resolve_left hi)) }
  have le : m ≤ M := MeasurableSpace.generateFrom_le (fun t ht => Or.inl (single t ht))
  change @MeasurableSet X m s ↔ covered s ∨ covered sᶜ
  let := m
  have hm (t : Set X) : covered t → MeasurableSet t := by
    rintro ⟨u, hu, rfl⟩
    exact MeasurableSet.iUnion (fun i => MeasurableSpace.measurableSet_generateFrom (hu i))
  exact ⟨le s, fun h => h.elim (hm s) (fun ht => by simpa using (hm sᶜ ht).compl)⟩
