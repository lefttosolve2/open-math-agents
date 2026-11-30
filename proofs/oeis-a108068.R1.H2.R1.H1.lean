import OMAReductions.R_oeis_a108068_R1_H2_R1

open OMA.S_oeis_a108068

lemma OMA.cover_card (s u b : Finset (ℕ × ℕ))
    (h : s ⊆ u ∪ u.image Prod.swap ∪ b) :
    s.card ≤ 2 * u.card + b.card := by
  calc
    s.card ≤ (u ∪ u.image Prod.swap ∪ b).card := Finset.card_le_card h
    _ ≤ (u ∪ u.image Prod.swap).card + b.card := Finset.card_union_le _ _
    _ ≤ u.card + (u.image Prod.swap).card + b.card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ u.card + u.card + b.card :=
      Nat.add_le_add_right (Nat.add_le_add_left Finset.card_image_le _) _
    _ = 2 * u.card + b.card := by omega

theorem OMA.solution : OMA.R_oeis_a108068_R1_H2_R1.H1 := by
  classical
  intro n
  by_cases hn : n ≤ 1
  · interval_cases n
    · have hz : a 0 = 0 := by simp [a, Nat.factorial_ne_zero]
      rw [hz]
      exact Nat.zero_le _
    · have hb : a 1 ≤ 4 := by
        unfold a
        calc
          _ ≤ (Finset.range 2 ×ˢ Finset.range 2).card := Finset.card_filter_le _ _
          _ = 4 := by norm_num
      rw [if_pos (show ∃ k : ℕ, Nat.factorial k = 1 from ⟨0, rfl⟩)]
      omega
  let s := ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun p => Nat.factorial p.1 * Nat.factorial p.2 = n)
  let u := ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun p => 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
      Nat.factorial p.1 * Nat.factorial p.2 = n)
  have hsort (p : ℕ × ℕ) (hp : p ∈ s) (hi : 2 ≤ p.1) (hj : 2 ≤ p.2) :
      p ∈ u ∪ u.image Prod.swap := by
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    by_cases ho : p.1 ≤ p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hi, ho, he⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, hj, ?_, ?_⟩
      · simpa only [Finset.mem_product, Prod.fst_swap, Prod.snd_swap, and_comm] using hp
      · simpa using (le_of_not_ge ho)
      · simpa only [Prod.fst_swap, Prod.snd_swap, Nat.mul_comm] using he
  by_cases hf : ∃ k : ℕ, Nat.factorial k = n
  · obtain ⟨k, hk⟩ := hf
    have hk2 : 1 < k := by
      by_contra h
      have he : Nat.factorial k = 1 := Nat.factorial_eq_one.mpr (by omega)
      omega
    let b : Finset (ℕ × ℕ) :=
      ({0, 1} ×ˢ {k}) ∪ ({k} ×ˢ {0, 1})
    have hb : b.card ≤ 4 := by
      calc
        b.card ≤ (({0, 1} : Finset ℕ) ×ˢ {k}).card +
            (({k} : Finset ℕ) ×ˢ {0, 1}).card :=
          Finset.card_union_le _ _
        _ = 4 := by norm_num
    have hcover : s ⊆ u ∪ u.image Prod.swap ∪ b := by
      intro p hp
      obtain ⟨hp0, he⟩ := Finset.mem_filter.mp hp
      by_cases hi : 2 ≤ p.1
      · by_cases hj : 2 ≤ p.2
        · exact Finset.mem_union_left _ (hsort p hp hi hj)
        · have hj1 : Nat.factorial p.2 = 1 := Nat.factorial_eq_one.mpr (by omega)
          have heq : p.1 = k := (Nat.factorial_inj hk2).mp (by simpa [hj1, hk] using he.symm) |>.symm
          apply Finset.mem_union_right
          simp only [b, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton]
          right
          exact ⟨heq, by omega⟩
      · have hi1 : Nat.factorial p.1 = 1 := Nat.factorial_eq_one.mpr (by omega)
        have heq : p.2 = k := (Nat.factorial_inj hk2).mp (by simpa [hi1, hk] using he.symm) |>.symm
        apply Finset.mem_union_right
        simp only [b, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton]
        left
        exact ⟨by omega, heq⟩
    have hc := OMA.cover_card s u b hcover
    change s.card ≤ 2 * u.card + _
    rw [if_pos ⟨k, hk⟩]
    omega
  · have hcover : s ⊆ u ∪ u.image Prod.swap ∪ ∅ := by
      intro p hp
      have he := (Finset.mem_filter.mp hp).2
      have hi : 2 ≤ p.1 := by
        by_contra hi
        have hi1 : Nat.factorial p.1 = 1 := Nat.factorial_eq_one.mpr (by omega)
        exact hf ⟨p.2, by simpa [hi1] using he⟩
      have hj : 2 ≤ p.2 := by
        by_contra hj
        have hj1 : Nat.factorial p.2 = 1 := Nat.factorial_eq_one.mpr (by omega)
        exact hf ⟨p.1, by simpa [hj1] using he⟩
      exact Finset.mem_union_left _ (hsort p hp hi hj)
    have hc := OMA.cover_card s u ∅ hcover
    change s.card ≤ 2 * u.card + _
    simpa only [if_neg hf, Finset.card_empty] using hc
