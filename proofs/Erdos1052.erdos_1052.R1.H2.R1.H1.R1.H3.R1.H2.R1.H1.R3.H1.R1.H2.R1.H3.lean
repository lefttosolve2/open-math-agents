import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H3.R1.H3.lean (via LTS Wiki)
-- This step has word for word the same statement as step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H3.R1.H3,
-- and that step has a shorter proof on main. The proof below is that proof, with only the target name changed.

/-! The odd prime factor bound for unitary perfect numbers. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H3.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H3.R1
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R1.H3 := by
  intro n hn
  rw [← Finset.filter_ne' n.primeFactors 2]
  exact OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn

