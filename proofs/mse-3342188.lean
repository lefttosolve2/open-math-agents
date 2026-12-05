import OMAStatements.S_mse_3342188
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3342188.main := by
  have h2 : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega, h2 m, h2 (m + 1)]
  push_cast
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  constructor <;> nlinarith
