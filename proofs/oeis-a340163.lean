import OMAStatements.S_oeis_a340163
import Mathlib

namespace OMA.A340163Proof

open OMA.S_oeis_a340163

/-- The polynomial core: R^2 ≤ 4^n m (m+1) once 8 m ≥ 2^n. -/
lemma core (n : ℕ) (hn : 1 ≤ n) (m : ℝ) (hm : (2 : ℝ) ^ n ≤ 8 * m) :
    ((2 : ℝ) ^ n * m + 2 ^ (n - 1) - 1) ^ 2 ≤ (4 : ℝ) ^ n * (m * (m + 1)) := by
  set P : ℝ := (2 : ℝ) ^ n with hP
  have h2 : (2 : ℝ) ^ (n - 1) = P / 2 := by
    rw [hP, show n = (n - 1) + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring
  have h4 : (4 : ℝ) ^ n = P ^ 2 := by
    rw [hP, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have hP2 : 2 ≤ P := by
    rw [hP]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  rw [h2, h4]
  have hm0 : 0 ≤ m := by nlinarith
  nlinarith [sq_nonneg (P / 2 - 1), mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ P)]

lemma ineq_of (n m : ℕ) (hn : 1 < n) (hm : (2 : ℝ) ^ n ≤ 8 * (m : ℝ)) : Ineq n m := by
  unfold Ineq
  have hn0 : n ≠ 0 := by omega
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set x : ℝ := (m : ℝ) ^ ((1 : ℝ) / n) with hx
  set y : ℝ := ((m : ℝ) + 1) ^ ((1 : ℝ) / n) with hy
  have hx0 : 0 ≤ x := Real.rpow_nonneg hm0 _
  have hy0 : 0 ≤ y := Real.rpow_nonneg (by linarith) _
  have hxn : x ^ n = m := by
    rw [hx, one_div]; exact Real.rpow_inv_natCast_pow hm0 hn0
  have hyn : y ^ n = (m : ℝ) + 1 := by
    rw [hy, one_div]; exact Real.rpow_inv_natCast_pow (by linarith) hn0
  set R : ℝ := (2 : ℝ) ^ n * m + 2 ^ (n - 1) - 1 with hR
  have hR0 : 0 ≤ R := by
    have : (1 : ℝ) ≤ 2 ^ (n - 1) := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ 2 ^ n * m := by positivity
    rw [hR]; linarith
  have hsq : R ^ 2 ≤ ((x + y) ^ n) ^ 2 := by
    calc R ^ 2 ≤ (4 : ℝ) ^ n * (m * (m + 1)) := core n (by omega) m hm
      _ = (4 * (x * y)) ^ n := by rw [mul_pow, mul_pow, hxn, hyn]
      _ ≤ ((x + y) ^ 2) ^ n :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (x - y)]) n
      _ = ((x + y) ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hle : R ≤ (x + y) ^ n :=
    (pow_le_pow_iff_left₀ hR0 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
  show R ^ ((1 : ℝ) / n) ≤ x + y
  calc R ^ ((1 : ℝ) / n) ≤ ((x + y) ^ n) ^ ((1 : ℝ) / n) :=
        Real.rpow_le_rpow hR0 hle (by positivity)
    _ = x + y := by rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) hn0

theorem main_proof : ∀ n : ℕ, 1 < n → a n ≤ ⌈(2 : ℝ) ^ ((n : ℤ) - 3)⌉₊ := by
  intro n hn
  apply Nat.sInf_le
  intro m hm
  apply ineq_of n m hn
  have h1 : (2 : ℝ) ^ ((n : ℤ) - 3) ≤ m := Nat.ceil_le.mp hm
  have h2 : (2 : ℝ) ^ ((n : ℤ) - 3) = 2 ^ n / 8 := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  rw [h2] at h1
  linarith

end OMA.A340163Proof

open OMA.A340163Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a340163.main := main_proof
