import OMAStatements.S_mo_225392
import Mathlib

open OMA.S_mo_225392

 theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  constructor
  · ext m
    constructor
    · rintro ⟨⟨hd, hl⟩, hu⟩
      dsimp [Mat, upper, lower, torus] at *
      grind
    · rintro ⟨hd, hl, hu⟩
      trivial
  constructor
  · intro h
    have hu : (!![1, 1; 0, 1] : Mat) ∈ upper := by
      simp [upper]
    rw [h] at hu
    simp [lower] at hu
  · intro t ht
    simp [upper, lower, ht]
