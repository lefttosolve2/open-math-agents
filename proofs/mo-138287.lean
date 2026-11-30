import OMAStatements.S_mo_138287

open OMA.S_mo_138287

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w huv hvw
  cases u <;> cases v <;> cases w <;> simp only [weight] at * <;> simp at huv hvw ⊢ <;>
    first
    | (left; linarith)
    | (right; linarith)
    | exact le_max_of_le_left (by linarith)
    | exact le_max_of_le_right (by linarith)
