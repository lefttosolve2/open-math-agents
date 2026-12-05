import OMAStatements.S_mo_310901
import Mathlib

open Set

 theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  constructor
  · rw [Finset.card_image_iff.mpr]
    · simp
      norm_cast
      ring
    · intro a ha b hb hab
      field_simp at *
      grind
  · intro z
    simp only [Finset.mem_Icc]
    constructor
    · intro h
      rw [abs_le] at h
      omega
    · intro h
      rw [abs_le]
      omega
