import OMAStatements.S_mo_128231
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c hφ hI hL x y hxy
  apply le_antisymm (hφ x y)
  have := hL (φ x) (φ y)
  rw [hI, hI, show I x + c - (I y + c) = I x - I y by ring, hxy] at this
  exact this
