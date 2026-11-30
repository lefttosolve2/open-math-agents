import OMAStatements.S_mo_199402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199402.main := by
  have h1 : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ 2 = (n : ℚ) * (n + 1) * (2 * n + 1) * (1 / 6) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (a := 1) (b := m) (by omega), ih]
      push_cast
      ring
  have h2 : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ 4 =
        (n : ℚ) * (n + 1) * (2 * n + 1) * ((3 * (n : ℚ) ^ 2 + 3 * n - 1) / 30) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (a := 1) (b := m) (by omega), ih]
      push_cast
      ring
  have h3 : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ 6 =
        (n : ℚ) * (n + 1) * (2 * n + 1) *
          ((3 * (n : ℚ) ^ 4 + 6 * (n : ℚ) ^ 3 - 3 * n + 1) / 42) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (a := 1) (b := m) (by omega), ih]
      push_cast
      ring
  intro n
  exact ⟨h1 n, h2 n, h3 n⟩
