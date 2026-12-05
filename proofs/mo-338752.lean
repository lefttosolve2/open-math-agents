import OMAStatements.S_mo_338752
import Mathlib

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_338752.main := by
  intro a b t u ha hb
  constructor
  · constructor
    · intro h
      have hh : a * u + t = b * t + u := by simpa using h 0
      linear_combination hh
    · intro h z
      linear_combination h
  constructor
  · intro haneq hrel
    refine ⟨-t / (a - 1), ?_, ?_⟩
    · field_simp
      ring
    · field_simp [sub_ne_zero.mpr haneq]
      linear_combination hrel
  · intro z w
    constructor
    · rw [dist_eq, dist_eq, show a*z+t-(a*w+t) = a*(z-w) by ring, norm_mul, ha, one_mul]
    · rw [dist_eq, dist_eq, show b*z+u-(b*w+u) = b*(z-w) by ring, norm_mul, hb, one_mul]
