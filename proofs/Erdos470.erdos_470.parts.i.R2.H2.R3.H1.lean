import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R3

-- Step Erdos470.erdos_470.parts.i.R2.H2.R3.H1: hypothesis H1 of reduction Erdos470.erdos_470.parts.i.R2.H2.R3
-- Credit: @vadimloginov
-- All divisors of an odd number are odd. A set of them containing some d ≥ 3 sums to at least 3;
-- otherwise the set is contained in {1} and sums to at most 1.

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3.H1 := by
  intro n hn s hs hsum
  by_cases h : ∃ d ∈ s, 3 ≤ d
  · obtain ⟨d, hd, h3⟩ := h
    have := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
    omega
  · push_neg at h
    have hsub : s ⊆ {1} := by
      intro d hd
      have hdv := hs hd
      rw [Nat.mem_divisors] at hdv
      have hodd : Odd d := Odd.of_dvd_nat hn hdv.1
      have h3 := h d hd
      rcases hodd with ⟨k, hk⟩
      rw [Finset.mem_singleton]
      omega
    have := Finset.sum_le_sum_of_subset (f := fun x => x) hsub
    simp at this
    omega
