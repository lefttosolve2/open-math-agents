import OMAStatements.S_mse_1015460
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1015460.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    show 2 ^ (m + 2) = 4 * 2 ^ m by ring, show 2 ^ (m + 1) = 2 * 2 ^ m by ring,
    show 8 ^ (m + 2) = 64 * 8 ^ m by ring]
  generalize 2 ^ m = A
  generalize 8 ^ m = B
  omega
