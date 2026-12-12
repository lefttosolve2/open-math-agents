import OMAStatements.S_mo_219488
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219488.main := by
  intro a b d
  have h1 : OMA.S_mo_219488.symmetricMatrix a b d = !![a, b; b, d] := rfl
  have h2 : OMA.S_mo_219488.ones = !![1, 1; 1, 1] := rfl
  rw [h1, h2]
  simp [Fin.sum_univ_two]
  ring
