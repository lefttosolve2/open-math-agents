import OMAStatements.S_mo_238558

theorem OMA.solution : type_of% @OMA.S_mo_238558.main := by
  have key : ∀ l : List ℕ, ∀ n : ℕ,
      n ∈ OMA.S_mo_238558.sums l ↔ ∃ t : List ℕ, t.Sublist l ∧ t.sum = n := by
    intro l
    induction l with
    | nil =>
      intro n
      simp only [OMA.S_mo_238558.sums, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨[], List.Sublist.refl _, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        rw [List.sublist_nil.mp ht]
        rfl
    | cons a l ih =>
      intro n
      simp only [OMA.S_mo_238558.sums, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (h | ⟨m, hm, rfl⟩)
        · obtain ⟨t, ht, rfl⟩ := (ih n).mp h
          exact ⟨t, List.Sublist.cons a ht, rfl⟩
        · obtain ⟨t, ht, rfl⟩ := (ih m).mp hm
          exact ⟨a :: t, List.Sublist.cons_cons a ht, by simp⟩
      · rintro ⟨t, ht, rfl⟩
        cases ht with
        | cons _ h => exact Or.inl ((ih _).mpr ⟨_, h, rfl⟩)
        | cons_cons _ h => exact Or.inr ⟨_, (ih _).mpr ⟨_, h, rfl⟩, by simp⟩
  intro l
  refine ⟨key l, ?_⟩
  have hsub : OMA.S_mo_238558.sums l ⊆ Finset.range (l.sum + 1) := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := (key l n).mp hn
    rw [Finset.mem_range]
    have h1 := ht.sum_le_sum (fun x _ => Nat.zero_le x)
    omega
  calc (OMA.S_mo_238558.sums l).card ≤ (Finset.range (l.sum + 1)).card :=
        Finset.card_le_card hsub
    _ = l.sum + 1 := Finset.card_range _
