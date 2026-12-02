import OMAStatements.S_mo_501516
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_501516.main := by
  exact fun _ _ _ _ _ _ _ _ f hf => f.isOpenMap hf
