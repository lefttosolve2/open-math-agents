import OMAReductions.R_oeis_a213883_R1
import Mathlib

/-! Explicit witnesses: 19, 199, 1999, 49999, 199999, 2999999. -/

theorem A213883Small : ∀ n : ℕ, n ≤ 6 → 1 ≤ n →
    ∃ k j : ℕ, 1 ≤ k ∧ j ≤ 9 ∧ ((10 ^ k - j) * 10 ^ n - 1).Prime := by
  intro n h6 h1
  interval_cases n
  · exact ⟨1, 8, le_refl _, by norm_num, by norm_num⟩
  · exact ⟨1, 8, le_refl _, by norm_num, by norm_num⟩
  · exact ⟨1, 8, le_refl _, by norm_num, by norm_num⟩
  · exact ⟨1, 5, le_refl _, by norm_num, by norm_num⟩
  · exact ⟨1, 8, le_refl _, by norm_num, by norm_num⟩
  · exact ⟨1, 7, le_refl _, by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a213883_R1.H1 := A213883Small
