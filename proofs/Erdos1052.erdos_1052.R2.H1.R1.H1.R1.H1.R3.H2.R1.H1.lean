import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R1.H1: the 2-adic count of odd prime
-- factors of a unitary perfect number is at most v2(n) + 1.
-- This is the root reduction's card_odd_primeFactors_le, rewritten from a filter to erase 2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R1.H1 := by
  intro n hn
  have h := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  rwa [Finset.filter_ne', ← Nat.factorization_def n Nat.prime_two] at h
