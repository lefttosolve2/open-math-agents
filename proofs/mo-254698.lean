import OMAStatements.S_mo_254698
import Mathlib.Tactic

open OMA.S_mo_254698

theorem OMA.solution : type_of% @OMA.S_mo_254698.main := by
  constructor
  · rintro ⟨x,y,z⟩ hp
    change x*y-z^2+1=0 at hp
    constructor
    · change y*x-(-z)^2+1=0
      nlinarith
    · change y*(x+y+2*z)-(-y-z)^2+1=0
      nlinarith
  · rintro ⟨x,y,z⟩
    simp [g1]
