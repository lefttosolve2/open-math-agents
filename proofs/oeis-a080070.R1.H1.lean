import OMAReductions.R_oeis_a080070_R1
-- Step oeis-a080070.R1.H1: hypothesis H1 of reduction oeis-a080070.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a080070

theorem OMA.solution : OMA.R_oeis_a080070_R1.H1 := by
  intro n hn
  have key : ∀ m < 101, decide (((seqT m).word.map not).reverse = (seqT m).word) =
      decide (m ∈ ({0, 1, 2, 4} : Finset ℕ)) := by
    decide +kernel
  exact decide_eq_decide.mp (key n (by omega))
