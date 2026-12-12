import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H2.lean (via LTS Wiki)
-- This step has word for word the same statement as step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H2,
-- and that step has a shorter proof on main. The proof below is that proof, with only the target name changed.

-- Original proof credit is retained in the repository history.

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R3.H3 := by
  intro n hn h
  have hu : Erdos1052.IsUnitaryPerfect n := by
    refine ⟨?_, hn⟩
    have hs := sum_udiv_eq_prod hn.ne'
    rw [sum_udiv_eq_sum_proper_add hn.ne', h] at hs
    omega
  simpa [Finset.filter_ne', Nat.factorization_def n Nat.prime_two] using
    card_odd_primeFactors_le hu
