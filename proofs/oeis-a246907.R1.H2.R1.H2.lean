import OMAReductions.R_oeis_a246907_R1_H2_R1
import Mathlib

/-!
Step H2 of the reduction oeis-a246907.R1.H2.R1: if `σ(n) ≥ 2n` then `N = n + σ(n) ≥ 3n` and
`σ(N) ≥ N + 1 > 3n`.
-/

open ArithmeticFunction OMA.R_oeis_a246907_R1_H2_R1 in
theorem OMA.solution : OMA.R_oeis_a246907_R1_H2_R1.H2 := by
  intro n hn _ hab heq
  have h := succ_le_sigma (n := n + sigma 1 n) (by omega)
  omega
