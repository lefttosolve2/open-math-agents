import OMAReductions.R_oeis_a166945_R1

-- Step oeis-a166945.R1.H1: finite range n <= 200 for the twin-prime record
-- conjecture.  The recurrence and primality are checked by kernel evaluation
-- over the finite set of indices; the record hypothesis is restricted to the
-- same finite set.

open Finset OMA.S_oeis_a166945

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a166945_R1.H1 := by
  intro n hn200 hn2 hrec hgt
  have hcheck : ∀ n ∈ Finset.Icc 2 200,
      (∀ k ∈ Finset.Icc 2 (n - 1), diff k < diff n) → 5 < diff n →
      Nat.Prime (diff n) ∧ Nat.Prime (diff n - 2) := by
    decide +kernel
  exact hcheck n (Finset.mem_Icc.mpr ⟨hn2, hn200⟩)
    (fun k hk => hrec k (Finset.mem_Icc.mp hk).1
      (by have := (Finset.mem_Icc.mp hk).2; omega)) hgt
