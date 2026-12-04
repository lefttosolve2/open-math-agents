import OMAReductions.R_oeis_a246907_R1_H2_R1
import Mathlib

/-!
Step H1 of the reduction oeis-a246907.R1.H2.R1: if `σ(n)` is even then `N = n + σ(n)` is even with
`N ≥ 2n + 2`, so `σ(N) ≥ 3N/2 + 1 > 3n`.
-/

open ArithmeticFunction OMA.R_oeis_a246907_R1_H2_R1 in
theorem OMA.solution : OMA.R_oeis_a246907_R1_H2_R1.H1 := by
  intro n hn hne hse heq
  have hs := succ_le_sigma hn
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ := hse
  have hN : n + sigma 1 n = 2 * (a + b) := by omega
  have h := three_mul_succ_le_sigma (c := a + b) (by omega)
  rw [hN] at heq
  omega
