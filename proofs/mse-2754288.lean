import OMAStatements.S_mse_2754288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2754288.main := by
  intro a ha
  have nd : ∀ p : ℕ, p ∣ 440 → 1 < p → ¬ (p : ℤ) ∣ a := by
    intro p hp hp1 hd
    have h1 : p ∣ Int.gcd a 440 := Int.dvd_gcd hd (by exact_mod_cast Int.natCast_dvd_natCast.mpr hp)
    rw [ha] at h1
    have := Nat.le_of_dvd (by norm_num) h1
    omega
  have h5 : (5 : ℤ) ∣ a ^ 20 - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    have hne : (a : ZMod 5) ≠ 0 := by
      intro h0
      exact nd 5 (by norm_num) (by norm_num) ((ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp h0)
    push_cast
    generalize (a : ZMod 5) = x at hne
    revert x
    decide
  have h11 : (11 : ℤ) ∣ a ^ 20 - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    have hne : (a : ZMod 11) ≠ 0 := by
      intro h0
      exact nd 11 (by norm_num) (by norm_num) ((ZMod.intCast_zmod_eq_zero_iff_dvd a 11).mp h0)
    push_cast
    generalize (a : ZMod 11) = x at hne
    revert x
    decide
  have h8 : (8 : ℤ) ∣ a ^ 20 - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    have key : ∀ x : ZMod 8, x ^ 20 - 1 = 0 ∨ x ^ 20 = 0 := by decide
    push_cast
    rcases key (a : ZMod 8) with h | h
    · exact h
    · exfalso
      have h' : ((8 : ℕ) : ℤ) ∣ a ^ 20 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 20) 8).mp (by push_cast; exact h)
      have h2 : (2 : ℤ) ∣ a := Int.prime_two.dvd_of_dvd_pow ((by norm_num : (2 : ℤ) ∣ ((8 : ℕ) : ℤ)).trans h')
      exact nd 2 (by norm_num) (by norm_num) (by exact_mod_cast h2)
  have c1 : IsCoprime (8 : ℤ) 5 := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have c2 : IsCoprime ((8 : ℤ) * 5) 11 := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have h := c2.mul_dvd (c1.mul_dvd h8 h5) h11
  have h440 : (440 : ℤ) ∣ a ^ 20 - 1 := by
    calc (440 : ℤ) = 8 * 5 * 11 := by norm_num
      _ ∣ _ := h
  exact (Int.modEq_iff_dvd.mpr h440).symm
