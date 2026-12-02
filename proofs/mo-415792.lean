import OMAStatements.S_mo_415792
import Mathlib

/-!
Proof of mo-415792. By Stirling's formula `n! ~ √(2nπ) (n/e)^n`
(`Stirling.factorial_isEquivalent_stirling`), so `n^(n-2)/n! ~ n^(n-2) / (√(2nπ) (n/e)^n)`,
and for `n ≥ 2` the right side equals `e^n / (√(2π) n² √n) = e^n n^(-5/2) / √(2π)`.
-/

open OMA.S_mo_415792 Asymptotics Filter

theorem OMA.solution : type_of% @OMA.S_mo_415792.main := by
  have h1 := (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ (n - 2)) (l := atTop)).div
    Stirling.factorial_isEquivalent_stirling
  refine h1.congr_right ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Pi.div_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : Real.sqrt (2 * n * Real.pi) = Real.sqrt (2 * Real.pi) * Real.sqrt n := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have hr : (n : ℝ) ^ (-(5 / 2 : ℝ)) = 1 / ((n : ℝ) ^ 2 * Real.sqrt n) := by
    rw [Real.rpow_neg hn0.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hn0]
    norm_num
  have hp : (n : ℝ) ^ n = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have he : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hs2 : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hpos : 0 < (n : ℝ) ^ (n - 2) := by positivity
  rw [hs, hr, div_pow, hp, he]
  field_simp
