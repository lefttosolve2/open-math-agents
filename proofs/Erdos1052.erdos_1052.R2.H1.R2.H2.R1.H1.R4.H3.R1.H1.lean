import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H3.R1.H1`

If `p ∣ 1 + x^(4f)` then `y = x^f` satisfies `y^4 = -1` in `ZMod p`, so `y` has order `8`,
which divides `p - 1`; this contradicts `p ≡ 5 (mod 8)`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1.H1 := by
  intro p x e hp h5 h4 hdvd
  haveI := Fact.mk hp
  obtain ⟨f, rfl⟩ := h4
  have h0 : ((1 + x ^ (4 * f) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  push_cast at h0
  set y : ZMod p := (x : ZMod p) ^ f with hy
  have hy4 : y ^ 4 = -1 := by
    rw [hy, ← pow_mul, mul_comm]
    linear_combination h0
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h5
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have : (2 : ZMod p) = 0 := by linear_combination -h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2
    exact hp2 this
  have hord : orderOf y = 2 ^ (2 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, hy4]
      exact hne
    · rw [show (2 : ℕ) ^ (2 + 1) = 4 * 2 by norm_num, pow_mul, hy4]
      norm_num
  have hy0 : y ≠ 0 := by
    intro h
    rw [h] at hy4
    norm_num at hy4
  have hdvd8 := ZMod.orderOf_dvd_card_sub_one hy0
  rw [hord] at hdvd8
  have hp1 : 1 ≤ p := hp.one_lt.le
  omega
