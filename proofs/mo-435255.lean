import OMAStatements.S_mo_435255
import Mathlib

open OMA.S_mo_435255

theorem OMA.solution : type_of% @OMA.S_mo_435255.main := by
  intro a b ha hb
  refine ⟨by nlinarith [sq_nonneg (a - b)], ⟨fun h => ?_, fun h => by rw [h]; ring⟩⟩
  have h2 : (a - b) ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2)
