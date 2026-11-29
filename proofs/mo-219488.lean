import OMAStatements.S_mo_219488
import Mathlib

open OMA.S_mo_219488 in
theorem OMA.solution : type_of% @OMA.S_mo_219488.main := by
  intro a b d
  have s00 : symmetricMatrix a b d 0 0 = a := rfl
  have s01 : symmetricMatrix a b d 0 1 = b := rfl
  have s10 : symmetricMatrix a b d 1 0 = b := rfl
  have s11 : symmetricMatrix a b d 1 1 = d := rfl
  have o00 : ones 0 0 = 1 := rfl
  have o01 : ones 0 1 = 1 := rfl
  have o10 : ones 1 0 = 1 := rfl
  have o11 : ones 1 1 = 1 := rfl
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, s00, s01, s10, s11, o00, o01,
    o10, o11]
  ring
