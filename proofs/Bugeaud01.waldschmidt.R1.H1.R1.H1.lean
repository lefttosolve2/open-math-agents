import OMAReductions.R_Bugeaud01_waldschmidt_R1_H1_R1
import Mathlib

/-!
# Proof of `Bugeaud01.waldschmidt.R1.H1.R1.H1`

Converts the positive integer-power lower bound `1 < (n : ℝ) ^ k * distToNearestInt (Real.exp n)`
into the real-exponent form `(n : ℝ) ^ (-c) < distToNearestInt (Real.exp n)` with `c = k`.
-/

open Filter

theorem OMA.solution :
    OMA.R_Bugeaud01_waldschmidt_R1_H1_R1.H1 := by
  rintro ⟨k, N, hk, hN⟩
  refine ⟨(k : ℝ), Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hNn : N ≤ n := le_trans (le_max_left N 1) hn
  have h1n : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one h1n)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have hlt : 1 < (n : ℝ) ^ k * distToNearestInt (Real.exp n) := hN n hNn
  have hrpow : (n : ℝ) ^ (-(k : ℝ)) = ((n : ℝ) ^ k)⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
  rw [hrpow]
  have hmul : (n : ℝ) ^ k * ((n : ℝ) ^ k)⁻¹ < (n : ℝ) ^ k * distToNearestInt (Real.exp n) := by
    rw [mul_inv_cancel₀ hpow_pos.ne']
    exact hlt
  exact lt_of_mul_lt_mul_left hmul hpow_pos.le
