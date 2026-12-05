import OMAStatements.S_mo_478472
import Mathlib

/-!
Write `n` in base `65536` with four digits (possible since `n < 2 ^ 64`), so `X ^ n` is the product
of the four powers `X ^ (65536 ^ i * dᵢ)`. Reduction modulo `g` is compatible with products
(`Polynomial.mul_modByMonic`, which holds for every `g`), which gives the claim.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_478472.main := by
  intro g n hn
  have hn' : n = 65536 ^ 0 * (n / 65536 ^ 0 % 65536) + 65536 ^ 1 * (n / 65536 ^ 1 % 65536) +
      (65536 ^ 2 * (n / 65536 ^ 2 % 65536) + 65536 ^ 3 * (n / 65536 ^ 3 % 65536)) := by
    have e2 : (65536 : ℕ) ^ 2 = 4294967296 := by norm_num
    have e3 : (65536 : ℕ) ^ 3 = 281474976710656 := by norm_num
    have e4 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    rw [e2, e3, pow_zero, pow_one]
    rw [e4] at hn
    omega
  show (((X ^ (65536 ^ 0 * (n / 65536 ^ 0 % 65536)) %ₘ g) *
      (X ^ (65536 ^ 1 * (n / 65536 ^ 1 % 65536)) %ₘ g)) %ₘ g *
      (((X ^ (65536 ^ 2 * (n / 65536 ^ 2 % 65536)) %ₘ g) *
      (X ^ (65536 ^ 3 * (n / 65536 ^ 3 % 65536)) %ₘ g)) %ₘ g)) %ₘ g = X ^ n %ₘ g
  have hX : (X : (ZMod 2)[X]) ^ n =
      (X ^ (65536 ^ 0 * (n / 65536 ^ 0 % 65536)) * X ^ (65536 ^ 1 * (n / 65536 ^ 1 % 65536))) *
      (X ^ (65536 ^ 2 * (n / 65536 ^ 2 % 65536)) * X ^ (65536 ^ 3 * (n / 65536 ^ 3 % 65536))) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← hn']
  rw [hX, mul_modByMonic (X ^ (65536 ^ 0 * (n / 65536 ^ 0 % 65536)) *
      X ^ (65536 ^ 1 * (n / 65536 ^ 1 % 65536))),
    mul_modByMonic (X ^ (65536 ^ 0 * (n / 65536 ^ 0 % 65536))),
    mul_modByMonic (X ^ (65536 ^ 2 * (n / 65536 ^ 2 % 65536)))]
