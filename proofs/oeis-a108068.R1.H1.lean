import OMAReductions.R_oeis_a108068_R1

/- Attainment of six ordered factorial-product representations at n = 720.
   This proves the existing H1 reduction step. The universal upper bound H2
   and the parent maximum-value conjecture are not proved here. -/

namespace A108068Certificate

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
    ((Finset.range 721 ×ˢ Finset.range 721).filter
      (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)) =
    ((Finset.range 7 ×ˢ Finset.range 7).filter
      (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · intro h
    have hi := index_lt_seven h.2
    have hj := index_lt_seven
      (show Nat.factorial p.2 * Nat.factorial p.1 = 720 by
        simpa only [Nat.mul_comm] using h.2)
    exact ⟨⟨hi, hj⟩, h.2⟩
  · rintro ⟨⟨hi, hj⟩, h⟩
    exact ⟨⟨by omega, by omega⟩, h⟩

end A108068Certificate

theorem OMA.solution : OMA.R_oeis_a108068_R1.H1 := by
  refine ⟨720, ?_⟩
  change ((Finset.range 721 ×ˢ Finset.range 721).filter
    (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)).card = 6
  rw [A108068Certificate.filter_eq]
  decide +kernel
