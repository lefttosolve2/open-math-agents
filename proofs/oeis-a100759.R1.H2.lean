import OMAReductions.R_oeis_a100759_R1

-- Step oeis-a100759.R1.H2: hypothesis H2 of reduction oeis-a100759.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a100759

theorem OMA.solution : OMA.R_oeis_a100759_R1.H2 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [seqList, ih]
