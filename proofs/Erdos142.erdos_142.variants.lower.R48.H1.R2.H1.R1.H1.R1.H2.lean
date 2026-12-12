import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1

-- Credit: @NathanNT
open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1_H1_R1.H2 := by
  intro p n k hp hn hk B avoid
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let part := fun x : ZMod p => (range n).filter fun j : ℕ => x + (j : ZMod p) ∈ B
  -- For each index the good translates contain a copy of B.
  have many (j : ℕ) :
      B.card ≤ (univ.filter fun x : ZMod p => x + (j : ZMod p) ∈ B).card := by
    apply card_le_card_of_injOn (fun b => b - (j : ZMod p))
    · intro b hb
      exact mem_filter.mpr ⟨mem_univ _, by simpa using hb⟩
    · intro b _ c _ eq
      exact sub_left_injective eq
  obtain ⟨x, _, best⟩ := exists_max_image (univ : Finset (ZMod p))
    (fun z => (part z).card) univ_nonempty
  refine ⟨part x, filter_subset _ _, ?_, ?_⟩
  · calc
      _ = ∑ _j ∈ range n, B.card := by simp
      _ ≤ ∑ j ∈ range n, (univ.filter fun z : ZMod p => z + (j : ZMod p) ∈ B).card :=
        sum_le_sum fun j _ => many j
      _ = ∑ z : ZMod p, (part z).card := by
        simp only [part, card_filter]
        rw [sum_comm]
      _ ≤ ∑ _z : ZMod p, (part x).card := sum_le_sum best
      _ = _ := by simp [ZMod.card]
  · intro a d hd prog
    have fst := prog ⟨0, by omega⟩
    have snd := prog ⟨1, by omega⟩
    simp only [zero_mul, add_zero, one_mul] at fst snd
    have short := mem_range.mp (mem_filter.mp snd).1
    have diff : (d : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff _ _).mp h)
      omega
    let u := x + (a : ZMod p)
    have pair : (u, u + (d : ZMod p)) ∈ B.offDiag := by
      refine mem_offDiag.mpr ⟨(mem_filter.mp fst).2, ?_, ?_⟩
      · simpa only [u, Nat.cast_add, add_assoc] using (mem_filter.mp snd).2
      · exact fun h => diff (add_left_cancel (show u + (d : ZMod p) = u + 0 from
          h.symm.trans (add_zero u).symm))
    apply avoid _ pair
    intro i
    change u + (i.val : ZMod p) * (u + d - u) ∈ B
    rw [add_sub_cancel_left]
    simpa only [u, Nat.cast_add, Nat.cast_mul, add_assoc] using (mem_filter.mp (prog i)).2
