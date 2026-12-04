import OMAStatements.S_mo_337585
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_337585.main := by
  let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨t, s, ?_, ?_, ?_⟩
  · change (Equiv.swap 0 1) ^ 2 = 1
    decide
  · change Equiv.swap 0 1 ≠ 1
    decide
  · change (Equiv.swap 0 1) * (Equiv.swap 1 2) ≠ (Equiv.swap 1 2) * (Equiv.swap 0 1)
    decide
