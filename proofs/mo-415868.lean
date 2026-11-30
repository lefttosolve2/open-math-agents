import OMAStatements.S_mo_415868

-- Credit: @Oceanswave
/-! Direct proof of `mo-415868`: a union-closed family of four sets has total cardinality at least 4. -/

theorem OMA.solution : type_of% @OMA.S_mo_415868.main := by
  intro A hcard hunion
  have hge1 : ∀ s : Finset (Finset (Fin 3)), (∀ x ∈ s, x ≠ ∅) → s.card ≤ ∑ x ∈ s, x.card := fun s hs => by
    have := Finset.sum_le_sum fun x hx => (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hs x hx)) : 1 ≤ x.card)
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using this
  by_cases h0 : (∅ : Finset (Fin 3)) ∈ A
  · set B := A.erase ∅
    have hBc : B.card = 3 := by rw [Finset.card_erase_of_mem h0, hcard]
    have hBne : ∀ x ∈ B, x ≠ ∅ := fun x hx => (Finset.mem_erase.mp hx).1
    have h2 : ∃ z ∈ B, 2 ≤ z.card := by
      by_contra h
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
      have hle : ∀ u ∈ B, u.card ≤ 1 := fun u hu => Nat.le_of_not_lt fun hlt => h ⟨u, hu, hlt⟩
      have hx1 : 1 ≤ x.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hBne x hx))
      have hy1 : 1 ≤ y.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (hBne y hy))
      have hxy1 : (x ∪ y).card ≤ 1 := hle (x ∪ y) (Finset.mem_erase.mpr
        ⟨fun he => hBne x hx (Finset.union_eq_empty.mp he).1, hunion x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩)
      exact hxy ((Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).trans
        (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm)
    obtain ⟨z, hz, hz2⟩ := h2
    have hsum1 : ∑ x ∈ B, x.card = ∑ x ∈ A, x.card := by simpa only [Finset.card_empty, zero_add] using Finset.add_sum_erase A Finset.card h0
    have hsum2 := Finset.add_sum_erase B Finset.card hz
    have hC := hge1 (B.erase z) fun x hx => hBne x (Finset.mem_of_mem_erase hx)
    have hCc : (B.erase z).card = 2 := by rw [Finset.card_erase_of_mem hz, hBc]
    omega
  · have := hge1 A fun x hx he => h0 (he ▸ hx); omega
