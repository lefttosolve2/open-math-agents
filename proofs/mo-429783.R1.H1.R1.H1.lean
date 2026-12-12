import OMAReductions.R_mo_429783_R1_H1_R1

open Finset

/-- The inclusive count at x is the strict count at x+1.
Use the count/nth adjunction twice to locate the entire fiber. -/
theorem OMA.solution : OMA.R_mo_429783_R1_H1_R1.H1 := by
  intro n k
  rw [← Nat.card_Ico]
  apply card_le_card
  intro x hx
  have h : Nat.count Nat.Prime (x+1) = k+1 := (mem_filter.mp hx).2
  have gc := Nat.gc_count_nth Nat.infinite_setOfPred_prime
  apply mem_Ico.mpr
  constructor
  · by_contra! lt
    have := (gc (x+1) k).mpr (Nat.succ_le_of_lt lt)
    exact Nat.not_succ_le_self k (h.ge.trans this)
  · exact (gc (x+1) (k+1)).mp h.le
