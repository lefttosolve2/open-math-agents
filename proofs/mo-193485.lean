import OMAStatements.S_mo_193485
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  constructor
  · rintro c r hr ⟨h1, h2⟩
    rw [abs_lt] at h1 h2
    linarith [h1.1, h1.2, h2.1, h2.2]
  · intro r hr
    exact ⟨0, 1, by simp [hr], by simp [hr]⟩
