import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R1.H2 := by
  intro d hd s hs
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (hs p hp).1.prime
  · intro p hp
    obtain ⟨_, ho⟩ := hs p hp
    have h1 : (2 : ZMod p) ^ d = 1 := by
      rw [← ho]
      exact pow_orderOf_eq_one _
    have hle : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle]
    push_cast
    rw [h1, sub_self]
