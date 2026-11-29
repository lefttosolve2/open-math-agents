import OMAReductions.R_oeis_a318351_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a318351_R1.H2 := by
  unfold OMA.R_oeis_a318351_R1.H2
  intro n p hp hp2 hs
  unfold OMA.S_oeis_a318351.a
  exact Nat.sInf_le ⟨hp, hp2, hs⟩
