import OMAStatements.S_oeis_a049828
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a049828.main := by
  intro n
  cases n with
  | zero => rfl
  | succ k =>
    unfold OMA.S_oeis_a049828.eucl
    cases k <;> simp [OMA.S_oeis_a049828.euclAux]
