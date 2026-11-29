import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R3.H3 := by
  intro a p r ha hp hr hne hdiv
  have hpos : 0 < 2 ^ a + 1 := by omega
  have hodd : Odd (2 ^ a + 1) := by
    rw [Nat.odd_iff]
    calc
      (2 ^ a + 1) % 2 = (2 ^ a % 2 + 1 % 2) % 2 := Nat.add_mod _ _ _
      _ = ((2 % 2) ^ a % 2 + 1 % 2) % 2 := by rw [Nat.pow_mod]
      _ = (0 ^ a % 2 + 1 % 2) % 2 := by simp [Nat.mod_self]
      _ = 1 := by
          rw [Nat.zero_pow (by omega : a ≠ 0), Nat.zero_mod, Nat.zero_add,
            Nat.mod_eq_of_lt (by decide : 1 < 2)]
  have hp2 : p ≠ 2 := by
    intro h
    have hd : 2 ∣ 2 ^ a + 1 := by
      rw [← h]
      exact dvd_trans (Nat.dvd_mul_right p r) hdiv
    exact (Nat.odd_iff_not_even.mp hodd) (Nat.even_iff_two_dvd.mpr hd)
  have hr2 : r ≠ 2 := by
    intro h
    have hd : 2 ∣ 2 ^ a + 1 := by
      rw [← h]
      exact dvd_trans (Nat.dvd_mul_left r p) hdiv
    exact (Nat.odd_iff_not_even.mp hodd) (Nat.even_iff_two_dvd.mpr hd)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  constructor
  · exact le_min.mpr ⟨hp3, hr3⟩
  · have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd hpos hdiv
    have hminpos : 0 < min p r := lt_of_lt_of_le hp.pos (min_le_left p r)
    rcases le_total p r with hpr | hrp
    · have hlt : p < r := lt_of_le_of_ne hpr hne
      calc
        (min p r) ^ 2 = p * p := by rw [min_eq_left hpr, Nat.pow_two]
        _ < p * r := Nat.mul_lt_mul_of_pos_left hlt hp.pos
        _ ≤ 2 ^ a + 1 := hle
    · have hlt : r < p := lt_of_le_of_ne hrp hne.symm
      calc
        (min p r) ^ 2 = r * r := by rw [min_eq_right hrp, Nat.pow_two]
        _ < r * p := Nat.mul_lt_mul_of_pos_left hlt hr.pos
        _ = p * r := by rw [Nat.mul_comm]
        _ ≤ 2 ^ a + 1 := hle
