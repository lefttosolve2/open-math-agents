import OMAReductions.R_oeis_a086667_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a086667_R1.H2 := by
  unfold OMA.R_oeis_a086667_R1.H2
  intro i k
  unfold OMA.S_oeis_a086667.window
  have h := Nat.mod_lt ⌊Real.pi * 10 ^ (i + k - 1)⌋₊ (Nat.pow_pos (by norm_num) : 0 < 10 ^ k)
  omega
