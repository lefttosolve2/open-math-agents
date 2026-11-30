import OMAStatements.S_mo_138287
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w huv hvw
  rw [le_max_iff]
  cases u <;> cases v <;> cases w <;> simp only [ne_eq, not_true_eq_false] at huv hvw <;>
    simp only [OMA.S_mo_138287.weight, Bool.false_eq_true, if_true, if_false] <;>
    first
    | (left; linarith)
    | (right; linarith)
