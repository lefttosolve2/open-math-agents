import OMAStatements.S_mse_803097
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_803097.main := by
  intro a
  have hm : ∀ (m : ℕ) [NeZero m], (∀ x : ZMod m, x ^ 15 - x ^ 3 = 0) → (m : ℤ) ∣ a ^ 15 - a ^ 3 := by
    intro m _ hx
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    push_cast
    exact hx _
  have h8 := hm 8 (by decide)
  have h9 := hm 9 (by decide)
  have h5 := hm 5 (by decide)
  have h7 := hm 7 (by decide)
  have h13 := hm 13 (by decide)
  push_cast at h8 h9 h5 h7 h13
  have c1 : IsCoprime (8 : ℤ) 9 := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have c2 : IsCoprime ((8 : ℤ) * 9) 5 := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have c3 : IsCoprime ((8 : ℤ) * 9 * 5) 7 := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have c4 : IsCoprime ((8 : ℤ) * 9 * 5 * 7) 13 := by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num
  have h := c4.mul_dvd (c3.mul_dvd (c2.mul_dvd (c1.mul_dvd h8 h9) h5) h7) h13
  calc ((2 : ℤ) ^ 15 - 2 ^ 3) = 8 * 9 * 5 * 7 * 13 := by norm_num
    _ ∣ _ := h
