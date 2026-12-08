import OMAStatements.S_mse_234304
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_234304.main := by
  have h1 : ∀ j : ℕ, 2 * ∑ i ∈ Finset.range (j + 1), i = j * (j + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have h2 : ∀ k : ℕ, 6 * ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1), i = k * (k + 1) * (k + 2) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have := h1 (m + 1)
      nlinarith [this]
  have h3 : ∀ n : ℕ, 24 * ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1), i = n * (n + 1) * (n + 2) * (n + 3) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have := h2 (m + 1)
      nlinarith [this]
  refine ⟨h3, ?_⟩
  show ∑ k ∈ Finset.range (20 + 1), ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1), i = 8855
  have := h3 20
  omega
