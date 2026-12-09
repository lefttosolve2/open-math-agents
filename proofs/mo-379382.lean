import OMAStatements.S_mo_379382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  constructor
  · rintro ⟨r, h1, h2⟩
    linear_combination (-4*a) * h1 + (2*a*r + b) * h2
  · intro h
    refine ⟨-b/(2*a), ?_, ?_⟩
    · grind
    · field_simp
      ring
