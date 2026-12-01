import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R2.H2 := by
  intro d hd s hs
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine Finset.prod_primes_dvd (2 ^ d - 1) (fun p hp => (hs p hp).1.prime) (fun p hp => ?_)
  obtain ⟨hpp, ho⟩ := hs p hp
  have : Fact p.Prime := ⟨hpp⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
  have : (2 : ZMod p) ^ d = 1 := by rw [← ho]; exact pow_orderOf_eq_one _
  simp [this]
