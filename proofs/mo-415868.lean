import OMAStatements.S_mo_415868

theorem OMA.solution : type_of% @OMA.S_mo_415868.main := by
  intro A hA hUnion
  -- There are at least three nonempty members.
  let D := A.erase ∅
  have hD : 3 ≤ D.card := by
    by_cases h : ∅ ∈ A
    · simp [D, Finset.card_erase_of_mem h, hA]
    · simp [D, Finset.erase_eq_of_notMem h, hA]
  have hpos (x : Finset (Fin 3)) (hx : x ∈ D) : 0 < x.card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hx).1)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
  -- The union of two distinct nonempty members contains at least two elements.
  let u := x ∪ y
  have hu : 2 ≤ u.card := by
    have hxle : x.card ≤ u.card := Finset.card_le_card (Finset.subset_union_left : x ⊆ u)
    have hyle : y.card ≤ u.card := Finset.card_le_card (Finset.subset_union_right : y ⊆ u)
    have hxpos := hpos x hx
    have hypos := hpos y hy
    by_contra! h
    have hux : u.card ≤ x.card := by omega
    have huy : u.card ≤ y.card := by omega
    have hxu : x = u := Finset.eq_of_subset_of_card_le Finset.subset_union_left hux
    have hyu : y = u := Finset.eq_of_subset_of_card_le Finset.subset_union_right huy
    exact hxy (hxu.trans hyu.symm)
  have huD : u ∈ D := Finset.mem_erase.mpr
    ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)),
      hUnion x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
  calc
    4 ≤ (D.erase u).card + u.card := by rw [Finset.card_erase_of_mem huD]; omega
    _ ≤ (∑ z ∈ D.erase u, z.card) + u.card := by
      apply Nat.add_le_add_right
      simpa using (Finset.sum_le_sum (f := fun _ : Finset (Fin 3) => 1)
        (g := Finset.card) (s := D.erase u) (fun z hz => hpos z (Finset.mem_of_mem_erase hz)))
    _ = ∑ z ∈ D, z.card := Finset.sum_erase_add D _ huD
    _ ≤ ∑ z ∈ A, z.card := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
