import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1
import Mathlib

-- Every prime r dividing (1 + q^(4f))/2 is odd and has (q^f)^4 = -1 modulo r,
-- so q^f has order exactly 8 in the units of ZMod r, hence 8 divides r - 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1.H1 := by
  intro q e hq hq3 he h4
  obtain ⟨f, rfl⟩ := h4
  have hqe8 : q ^ (4 * f) % 8 = 1 := by
    have h2 : q ^ 2 % 8 = 1 := by
      obtain ⟨k, rfl⟩ := hq
      have : (2 * k + 1) % 8 = 1 ∨ (2 * k + 1) % 8 = 3 ∨ (2 * k + 1) % 8 = 5 ∨ (2 * k + 1) % 8 = 7 := by omega
      rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
    rw [show 4 * f = 2 * (2 * f) by ring, pow_mul, Nat.pow_mod, h2]; simp
  have hbig : 81 ≤ q ^ (4 * f) :=
    calc 81 = 3 ^ 4 := by norm_num
      _ ≤ q ^ 4 := Nat.pow_le_pow_left hq3 4
      _ ≤ q ^ (4 * f) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨N, hN⟩ : ∃ N, N = (1 + q ^ (4 * f)) / 2 := ⟨_, rfl⟩
  rw [← hN]
  have hr : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hrd : N.minFac ∣ 1 + q ^ (4 * f) := by
    rw [show 1 + q ^ (4 * f) = 2 * N by omega]
    exact Dvd.dvd.mul_left (Nat.minFac_dvd N) 2
  have hr2 : N.minFac ≠ 2 := by
    intro h
    have : 2 ∣ N := h ▸ Nat.minFac_dvd N
    omega
  have := Fact.mk hr
  have hx : ((q ^ f : ℕ) : ZMod N.minFac) ^ 4 = -1 := by
    have h0 : ((1 + q ^ (4 * f) : ℕ) : ZMod N.minFac) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrd
    push_cast at h0 ⊢
    linear_combination h0
  have hx8 : ((q ^ f : ℕ) : ZMod N.minFac) ^ 2 ^ (2 + 1) = 1 := by
    rw [show (2 : ℕ) ^ (2 + 1) = 4 * 2 by norm_num, pow_mul, hx]; norm_num
  have hx4 : ¬ ((q ^ f : ℕ) : ZMod N.minFac) ^ 2 ^ 2 = 1 := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, hx]
    intro h
    have h2 : ((2 : ℕ) : ZMod N.minFac) = 0 := by push_cast; linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
  have hne : ((q ^ f : ℕ) : ZMod N.minFac) ≠ 0 := by
    intro h
    rw [h] at hx
    exact one_ne_zero (show (1 : ZMod N.minFac) = 0 by linear_combination hx)
  have hdvd := ZMod.orderOf_dvd_card_sub_one hne
  rw [orderOf_eq_prime_pow hx4 hx8] at hdvd
  norm_num at hdvd
  have := hr.two_le
  omega
