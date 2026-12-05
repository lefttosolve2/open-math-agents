import OMAStatements.S_mo_319896
import Mathlib

open OMA.S_mo_319896 in
theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hd n
  constructor
  · intro i h x
    funext k
    obtain ⟨k, hk⟩ := k
    simp only [s]
    split_ifs <;> first | (exfalso; omega) | rfl | exact (hd _ _ _).symm | exact hd _ _ _ |
      (congr 1 <;> (try ext) <;> simp <;> omega) | skip
  · intro i j hi hj x hij
    funext k
    obtain ⟨k, hk⟩ := k
    simp only [s]
    split_ifs <;> first | (exfalso; omega) | rfl |
      (congr 1 <;> (try ext) <;> simp <;> omega) | skip
