import OMAStatements.S_mo_377606
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377606.main := by
  intro n l hbase hirr
  have hnot : ∀ i : Fin l.length, l.get i ∉ l.take i := by
    intro i hm
    obtain ⟨g, hg1, hg2⟩ := hirr i
    exact hg2 (hg1 _ hm)
  have hnd : l.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h1 : l[i] ∈ l.take j := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [List.length_take]; omega, ?_⟩
      simp
    intro heq
    apply hnot ⟨j, hj⟩
    simp only [List.get_eq_getElem]
    rw [← heq]; exact h1
  have hcardT : ∀ i : ℕ, i ≤ l.length → (l.take i).toFinset.card = i := by
    intro i hi
    rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _))]
    simp; omega
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos l.length with h0 | hpos
    · omega
    · have hi : l.length - 1 < l.length := by omega
      obtain ⟨g, hg1, hg2⟩ := hirr ⟨l.length - 1, hi⟩
      simp only [List.get_eq_getElem] at hg1 hg2
      set x := l[l.length - 1] with hx
      set T := (l.take (l.length - 1)).toFinset with hT
      have hxT : x ∉ T := by
        have := hnot ⟨l.length - 1, hi⟩
        simpa [hT, hx] using this
      have hgT : g x ∉ T := by
        intro hm
        have : g (g x) = g x := hg1 _ (by simpa [hT] using hm)
        exact hg2 (g.injective this)
      have hne : x ≠ g x := fun h => hg2 h.symm
      have hc : (insert x (insert (g x) T)).card = l.length - 1 + 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hgT,
          hcardT _ (by omega)]
        simp [hne, hxT]
      have := Finset.card_le_univ (insert x (insert (g x) T))
      simp at this
      omega
  · by_contra hlt
    push_neg at hlt
    have hc : l.toFinset.card ≤ l.length := List.toFinset_card_le l
    have h2 : 1 < (l.toFinsetᶜ).card := by
      rw [Finset.card_compl]; simp; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    have := hbase (Equiv.swap a b) (by
      intro x hx
      apply Equiv.swap_apply_of_ne_of_ne
      · rintro rfl; simp at ha; exact ha hx
      · rintro rfl; simp at hb; exact hb hx)
    have h3 := congrArg (fun f => f a) this
    simp at h3
    exact hab h3.symm