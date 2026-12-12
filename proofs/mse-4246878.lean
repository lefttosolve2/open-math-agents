import OMAStatements.S_mse_4246878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4246878.main := by
  intro n
  have key : ∀ x : ZMod 3, x ≠ 0 ↔ x ^ 2 - 1 = 0 := by decide
  have h1 := ZMod.intCast_zmod_eq_zero_iff_dvd n 3
  have h2 := ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 2 - 1) 3
  push_cast at h1 h2
  rw [← h1, ← h2]
  exact key _
