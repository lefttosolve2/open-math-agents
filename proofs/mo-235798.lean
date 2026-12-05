import OMAStatements.S_mo_235798
import Mathlib

open OMA.S_mo_235798


theorem OMA.solution : type_of% @OMA.S_mo_235798.main := by
  intro κ h
  have h2 : (2 : Cardinal) ≤ κ := le_trans (by exact_mod_cast (Cardinal.nat_lt_aleph0 2).le) h
  have h0 : (2 : Cardinal) ≠ 0 := ne_of_gt (by exact_mod_cast (show (0:ℕ) < 2 by norm_num))
  refine ⟨by rw [one_mul, Cardinal.mul_eq_right h h2 h0], ?_⟩
  exact_mod_cast (show (1:ℕ) ≠ 2 by decide)
