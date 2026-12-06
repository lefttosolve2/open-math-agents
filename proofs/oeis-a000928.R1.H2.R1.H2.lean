import OMAReductions.R_oeis_a000928_R1_H2_R1

-- Step oeis-a000928.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a000928.R1.H2.R1
-- Credit: @Stewasev
-- H2 := ∀ x : ℕ,   Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card

theorem OMA.solution : OMA.R_oeis_a000928_R1_H2_R1.H2 := by
  intro x
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
