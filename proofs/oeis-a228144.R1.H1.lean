import OMAReductions.R_oeis_a228144_R1
import Mathlib

/-! Explicit witnesses: 109, 1399, 13999, 139999, 1199999, 16999999. -/

theorem A228144Small : ∀ n : ℕ, n ≤ 6 → 1 ≤ n → ∃ k j m : ℕ, n < k ∧ j ∈ Finset.Icc 1 9 ∧
    m ∈ Finset.Icc 1 9 ∧ (j * 10 ^ k + m * 10 ^ n - 1).Prime := by
  intro n h6 h1
  interval_cases n
  · exact ⟨2, 1, 1, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨3, 1, 4, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨4, 1, 4, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨5, 1, 4, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨6, 1, 2, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨7, 1, 7, by norm_num, by simp, by simp, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a228144_R1.H1 := A228144Small
