import OMAStatements.S_mo_369735
import Mathlib

open OMA.S_mo_369735 in
theorem OMA.solution : type_of% @OMA.S_mo_369735.main := by
  have hodd : ∀ k : ℕ, oddSum k = k ^ 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold oddSum at ih ⊢
      rw [Finset.sum_range_succ, ih]
      ring
  constructor
  · intro n
    unfold alg
    rw [Nat.findGreatest_eq_iff]
    refine ⟨Nat.sqrt_le_self n, fun _ => ?_, fun j hj _ => ?_⟩
    · rw [hodd]
      exact Nat.sqrt_le' n
    · rw [hodd]
      exact not_le.mpr (Nat.sqrt_lt'.mp hj)
  · intro n d
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]
    congr 1
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg n),
      show (100 : ℝ) ^ d = (10 ^ d) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.sqrt_sq (by positivity)]
