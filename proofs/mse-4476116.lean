import OMAStatements.S_mse_4476116
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4476116.main := by
  intro G _ n m hn hc x y hxy
  have hxy' : x ^ m = y ^ m := hxy
  have hb : ((1 : ℕ) : ℤ) = n * Nat.gcdA n m + m * Nat.gcdB n m := by
    rw [← hc.gcd_eq_one]
    exact Nat.gcd_eq_gcd_ab n m
  have key : ∀ z : G, z = (z ^ m) ^ Nat.gcdB n m := by
    intro z
    calc z = z ^ ((1 : ℕ) : ℤ) := by simp
      _ = z ^ ((n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m) := by rw [hb]
      _ = (z ^ n) ^ Nat.gcdA n m * (z ^ m) ^ Nat.gcdB n m := by
        rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = (z ^ m) ^ Nat.gcdB n m := by rw [hn z, one_zpow, one_mul]
  rw [key x, key y, hxy']
