import OMAStatements.S_mo_369735
import Mathlib

open OMA.S_mo_369735

theorem oddSum_eq (k : ℕ) : oddSum k = k ^ 2 := by
  induction k with
  | zero => simp [oddSum]
  | succ k ih =>
    unfold oddSum at *
    rw [Finset.sum_range_succ, ih]; ring

theorem OMA.solution : type_of% @OMA.S_mo_369735.main := by
  constructor
  · intro n
    unfold alg
    simp only [oddSum_eq]
    apply le_antisymm
    · have := Nat.findGreatest_spec (P := fun k => k ^ 2 ≤ n) (Nat.zero_le n) (by simp)
      exact Nat.le_sqrt'.2 this
    · apply Nat.le_findGreatest (Nat.sqrt_le_self n)
      rw [sq]; exact Nat.sqrt_le n
  · intro n d
    have h : Real.sqrt (n : ℝ) * (10 : ℝ) ^ d = Real.sqrt ((n * 100 ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg _)]
      congr 1
      rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul,
        Real.sqrt_sq (by positivity)]
    rw [h, Real.nat_floor_real_sqrt_eq_nat_sqrt]
