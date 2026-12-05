import OMAStatements.S_mse_685432
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_685432.main := by
  intro a b c ha hb hc _ hbc _ h
  have key : (b - c) ^ 2 = (2 * a - (b + c)) * (2 * a + 3 * (b + c)) := by linear_combination (-4) * h
  have hpos : 0 < (b - c) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hbc)))
  have hs : 0 < 2 * a + 3 * (b + c) := by linarith
  rcases lt_trichotomy (2 * a - (b + c)) 1 with h1 | h1 | h1
  · have h0 : 2 * a - (b + c) ≤ 0 := by omega
    nlinarith
  · have e : (b - c) ^ 2 = 8 * a - 3 := by rw [key, h1]; linarith
    have hz : ∀ x : ZMod 8, x ^ 2 ≠ -3 := by decide
    have h8 := congrArg (fun z : ℤ => (z : ZMod 8)) e
    simp only [Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at h8
    rw [show (8 : ZMod 8) = 0 by decide, zero_mul, zero_sub] at h8
    exact absurd h8 (hz _)
  · have h2 : 2 ≤ 2 * a - (b + c) := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) hs.le]
