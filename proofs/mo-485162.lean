import OMAStatements.S_mo_485162
import Mathlib

open OMA.S_mo_485162 in
theorem OMA.solution : type_of% @OMA.S_mo_485162.main := by
  have r : ∀ m : ℕ, B (m + 1) = 2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 1) * B m := by
    intro m
    have h := Nat.succ_mul_centralBinom_succ m
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have h' : ((m : ℚ) + 1) * B (m + 1) = 2 * (2 * (m : ℚ) + 1) * B m := by
      unfold B
      exact_mod_cast h
    have hm : (m : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    linarith
  constructor
  · intro n
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
    rw [r n, r (2 * n)]
    push_cast
    field_simp
    ring
  · intro n k
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℚ) + k + 1 ≠ 0 := by positivity
    rw [r n, r (n + k)]
    push_cast
    field_simp
    ring
