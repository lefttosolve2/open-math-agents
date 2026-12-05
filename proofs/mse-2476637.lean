import OMAStatements.S_mse_2476637
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2476637.main := by
  intro p q h
  by_cases hq : q = 0
  · subst hq
    simp at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    exact irrational_sqrt_two ⟨-p / q, by push_cast; field_simp; linarith⟩
