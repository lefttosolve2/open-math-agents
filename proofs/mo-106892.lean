import OMAStatements.S_mo_106892
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_106892.main := by
  intro a b c d hab hcd
  constructor
  · intro h
    exact ⟨by linarith, by linarith, h, by linarith⟩
  · rintro ⟨_, _, h, _⟩
    exact h
