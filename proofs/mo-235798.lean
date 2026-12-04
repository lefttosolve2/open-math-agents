import OMAStatements.S_mo_235798
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235798.main := by
  intro κ h
  have h2 : (2 : Cardinal) ≤ κ := le_trans (by exact_mod_cast (Cardinal.nat_lt_aleph0 2).le) h
  refine ⟨?_, ?_⟩
  · rw [one_mul, Cardinal.mul_eq_right h h2 two_ne_zero]
  · exact_mod_cast (by decide : (1:ℕ) ≠ 2)
