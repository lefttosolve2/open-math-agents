import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R3.H2.R3.H1
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R3.H1 := by
  intro p r hp hp2 hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have h2_ne_zero : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hd2
    have hge := hp.two_le
    omega
  have hr : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hdvd
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hdvd
    have hge := hp.two_le
    omega
  have hz : ((2 ^ r + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (2 ^ r + 1) p).mpr hdvd
  push_cast at hz
  have h2r_neg : (2 : ZMod p) ^ r = -1 := by
    calc (2 : ZMod p) ^ r = ((2 : ZMod p) ^ r + 1) - 1 := by ring
      _ = 0 - 1 := by rw [hz]
      _ = -1 := by ring
  have h2_2r : (2 : ZMod p) ^ (2 * r) = 1 := by
    rw [mul_comm 2 r, pow_mul, h2r_neg]
    ring
  have hd_2r : orderOf (2 : ZMod p) ∣ 2 * r := orderOf_dvd_of_pow_eq_one h2_2r
  have hd_ne : orderOf (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hd_2r
    omega
  have hd_pm1 : orderOf (2 : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2_ne_zero)
  have hd_not_r : ¬ orderOf (2 : ZMod p) ∣ r := by
    intro hdr
    have h1 : (2 : ZMod p) ^ r = 1 := orderOf_dvd_iff_pow_eq_one.mp hdr
    have h20 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = (2 : ZMod p) ^ r + 1 := by rw [h1]; ring
        _ = 0 := hz
    exact h2_ne_zero h20
  exact ⟨hd_ne, hd_pm1, hd_2r, hd_not_r⟩
