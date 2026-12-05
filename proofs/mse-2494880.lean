import OMAStatements.S_mse_2494880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2494880.main := by
  intro n
  have hS : ∀ m : ℕ, 2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega), mul_add, ih]
      ring
  have hC : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, k ^ 3 = (∑ k ∈ Finset.Icc 1 m, k) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega), Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega), ih]
      have h2 : 2 * (∑ k ∈ Finset.Icc 1 m, k) * (m + 1) = m * (m + 1) * (m + 1) := by rw [hS m]
      nlinarith [h2]
  rw [hC, sq]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm
