import OMAStatements.S_mse_2779542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2779542.main := by
  intro L h0 h1 hs
  have key : ∀ n, L (n + 1) ^ 2 = L (n + 2) * L n + 5 * (-1) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h2 := hs 0
      simp only [zero_add] at h2 ⊢
      rw [h2, h0, h1]
      norm_num
    | succ k ih =>
      have ih' : L (k + 1) ^ 2 = L (k + 1 + 1) * L k + 5 * (-1) ^ (k + 1) := ih
      have e2 : L (k + 1 + 1) = L (k + 1) + L k := hs k
      have e3 : L (k + 1 + 2) = L (k + 1 + 1) + L (k + 1) := hs (k + 1)
      rw [e3]
      linear_combination (L (k + 1 + 1)) * e2 - ih'
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 + 1 = m + 2 from rfl, show m + 1 - 1 = m by omega]
  exact key m
