import OMAStatements.S_mo_198156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa using h
  · intro x y h
    constructor
    · nlinarith
    · constructor
      · intro he
        have hz : y = 0 := by linarith
        refine ⟨?_, hz⟩
        subst y
        have hp : (x - 1) * (x + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hp with ha | hb
        · left; linarith
        · right; linarith
      · rintro ⟨_, rfl⟩
        simp
