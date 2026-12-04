import OMAStatements.S_mse_1132741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1132741.main := by
  have h1 : ∀ n : ℕ, 4 * ∑ r ∈ Finset.Icc 1 n, r ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  have h2 : ∀ n : ℕ, 2 * ∑ r ∈ Finset.Icc 1 n, r = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  have h3 : ∀ n : ℕ, 6 * ∑ r ∈ Finset.Icc 1 n, r ^ 2 = n * (n + 1) * (2 * n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  refine ⟨10, ⟨by norm_num, ?_⟩, ?_⟩
  · decide
  · rintro m ⟨hm, heq⟩
    have a := h1 m
    have b := h2 m
    have c := h3 m
    have key : 3 * (m ^ 2 * (m + 1) ^ 2) + 6 * (m * (m + 1)) = 16 * (m * (m + 1) * (2 * m + 1)) := by
      linarith [a, b, c, heq]
    have hpos : 0 < m * (m + 1) := by positivity
    have key2 : 3 * m * (m + 1) + 6 = 16 * (2 * m + 1) := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      nlinarith [key]
    have hle : m ≤ 10 := by nlinarith [key2]
    clear a b c heq key
    interval_cases m <;> omega
