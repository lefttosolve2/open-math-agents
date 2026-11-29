import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2.H3 := by
  intro a ha
  have hodd : Odd (2 ^ a + 1) := by
    rw [Nat.odd_iff]
    calc
      (2 ^ a + 1) % 2 = (2 ^ a % 2 + 1 % 2) % 2 := Nat.add_mod _ _ _
      _ = ((2 % 2) ^ a % 2 + 1 % 2) % 2 := by rw [Nat.pow_mod]
      _ = (0 ^ a % 2 + 1 % 2) % 2 := by simp [Nat.mod_self]
      _ = 1 := by
          rw [Nat.zero_pow (by omega : a ≠ 0), Nat.zero_mod, Nat.zero_add,
            Nat.mod_eq_of_lt (by decide : 1 < 2)]
  refine ⟨?_, hodd⟩
  rw [Nat.add_comm]
  exact Nat.factorization_eq_zero_of_not_dvd
    (fun hd => (Nat.odd_iff_not_even.mp hodd) (Nat.even_iff_two_dvd.mpr hd))
