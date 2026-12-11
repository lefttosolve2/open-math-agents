import OMAStatements.S_mse_4113276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4113276.main := by
  intro p hp h6
  have hodd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  have h5 : p % 5 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hX : (p : ℤ) ^ 4 - 10 * (p : ℤ) ^ 2 + 9 = 16 * (((k : ℤ) - 1) * k * (k + 1) * (k + 2)) := by
    rw [hk]
    push_cast
    ring
  have d8 : (8 : ℤ) ∣ ((k : ℤ) - 1) * k * (k + 1) * (k + 2) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (((k : ℤ) - 1) * k * (k + 1) * (k + 2)) 8).mp (by
      push_cast
      generalize (k : ZMod 8) = y
      revert y
      decide)
    exact_mod_cast this
  have B : ∀ x : ZMod 3, x ^ 4 - 10 * x ^ 2 + 9 = 0 := by decide
  have C : ∀ x : ZMod 5, x ≠ 0 → x ^ 4 - 10 * x ^ 2 + 9 = 0 := by decide
  have d128 : (128 : ℤ) ∣ (p : ℤ) ^ 4 - 10 * (p : ℤ) ^ 2 + 9 := by
    rw [hX, show (128 : ℤ) = 16 * 8 by norm_num]
    exact mul_dvd_mul_left 16 d8
  have d3 : (3 : ℤ) ∣ (p : ℤ) ^ 4 - 10 * (p : ℤ) ^ 2 + 9 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) ^ 4 - 10 * (p : ℤ) ^ 2 + 9) 3).mp (by
      push_cast
      apply B)
    exact_mod_cast this
  have d5 : (5 : ℤ) ∣ (p : ℤ) ^ 4 - 10 * (p : ℤ) ^ 2 + 9 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) ^ 4 - 10 * (p : ℤ) ^ 2 + 9) 5).mp (by
      push_cast
      apply C
      intro h0
      have := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero] at this
      omega)
    exact_mod_cast this
  have c1 : IsCoprime (128 : ℤ) 3 := ⟨-1, 43, by norm_num⟩
  have c2 : IsCoprime ((128 : ℤ) * 3) 5 := ⟨-1, 77, by norm_num⟩
  have := IsCoprime.mul_dvd c2 (IsCoprime.mul_dvd c1 d128 d3) d5
  rw [show (1920 : ℤ) = 128 * 3 * 5 by norm_num]
  exact this
