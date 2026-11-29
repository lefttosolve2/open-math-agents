import OMAStatements.S_arxiv_2611_33216
import Mathlib

open OMA.S_arxiv_2611_33216

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33216.main := by
  intro n hn v
  constructor
  · ext i
    simp [leftShift, rightShift]
  constructor
  · ext i
    simp [leftShift, rightShift]
  constructor
  · have h : ∀ k : ℕ, (leftShift n)^[k] v = fun i => v (i - k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        ext i
        simp [leftShift, Nat.cast_succ, sub_sub, add_comm]
    rw [h n]
    ext i
    simp
  · have h : ∀ k : ℕ, (rightShift n)^[k] v = fun i => v (i + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        ext i
        simp [rightShift, Nat.cast_succ, add_assoc, add_comm, add_left_comm]
    rw [h n]
    ext i
    simp