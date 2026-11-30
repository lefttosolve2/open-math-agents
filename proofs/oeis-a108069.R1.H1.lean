import OMAReductions.R_oeis_a108069_R1

/- Attainment of four ordered positive factorial-product pairs at n = 720.
   The pairs are (1, 6), (3, 5), (5, 3), and (6, 1); zero indices are excluded.
   The cutoff argument is adapted from proofs/oeis-a108068.R1.H1.lean at
   bd52a2fbaba43da1b990159816cfa1637ca36f15, under the repository Apache-2.0 licence.
   This proves the existing H1 only. The universal upper bound H2 is separate. -/

namespace A108069Certificate

lemma factorial_ge_5040 (i : ℕ) : 7 ≤ i → 5040 ≤ Nat.factorial i := by
  induction i with
  | zero =>
      intro h
      omega
  | succ i ih =>
      intro h
      by_cases hi : 7 ≤ i
      · have hb := ih hi
        rw [Nat.factorial_succ]
        nlinarith only [hb, Nat.zero_le (i * Nat.factorial i)]
      · have hi6 : i = 6 := by omega
        subst i
        decide

lemma index_lt_seven {i j : ℕ}
    (h : Nat.factorial i * Nat.factorial j = 720) : i < 7 := by
  have hj : 1 ≤ Nat.factorial j := Nat.factorial_pos j
  have hi : Nat.factorial i ≤ 720 := calc
    Nat.factorial i = Nat.factorial i * 1 := by simp
    _ ≤ Nat.factorial i * Nat.factorial j := Nat.mul_le_mul_left _ hj
    _ = 720 := h
  by_contra! hnot
  have hlarge := factorial_ge_5040 i hnot
  omega

lemma filter_eq :
    ((Finset.Icc 1 720 ×ˢ Finset.Icc 1 720).filter
      (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)) =
    ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
      (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · intro h
    have hi := index_lt_seven h.2
    have hj := index_lt_seven
      (show Nat.factorial p.2 * Nat.factorial p.1 = 720 by
        simpa only [Nat.mul_comm] using h.2)
    exact ⟨⟨⟨h.1.1.1, by omega⟩, ⟨h.1.2.1, by omega⟩⟩, h.2⟩
  · rintro ⟨⟨⟨hi, hI⟩, ⟨hj, hJ⟩⟩, h⟩
    exact ⟨⟨⟨hi, by omega⟩, ⟨hj, by omega⟩⟩, h⟩

end A108069Certificate

theorem OMA.solution : OMA.R_oeis_a108069_R1.H1 := by
  refine ⟨720, ?_⟩
  change ((Finset.Icc 1 720 ×ˢ Finset.Icc 1 720).filter
    (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)).card = 4
  rw [A108069Certificate.filter_eq]
  decide +kernel
