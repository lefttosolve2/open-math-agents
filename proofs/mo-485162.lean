import OMAStatements.S_mo_485162
import Mathlib

open OMA.S_mo_485162

theorem OMA.mo485162_step (m : ℕ) : B (m + 1) = 2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 1) * B m := by
  unfold B
  rw [← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose]
  have h := Nat.succ_mul_centralBinom_succ m
  have h' : ((m : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) = 2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
    exact_mod_cast h
  have hpos : (m : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_485162.main := by
  refine ⟨?_, ?_⟩
  · intro n
    rw [OMA.mo485162_step (2 * n), OMA.mo485162_step n]
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : ((2 * n : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    push_cast at h2 ⊢
    field_simp
    ring
  · intro n k
    rw [OMA.mo485162_step (n + k), OMA.mo485162_step n]
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : ((n + k : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    push_cast at h2 ⊢
    field_simp
    ring
