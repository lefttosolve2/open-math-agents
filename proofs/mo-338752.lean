import OMAStatements.S_mo_338752
import Mathlib

open MeasureTheory Set Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_338752.main := by
  intro a b t u ha hb
  refine ⟨⟨fun h => ?_, fun h z => ?_⟩, fun h1 h => ?_, fun z w => ?_⟩
  · have := h 0; linear_combination this
  · linear_combination h
  · have h1' : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    refine ⟨t / (1 - a), by field_simp; ring, ?_⟩
    field_simp
    linear_combination -h
  · simp only [dist_eq_norm]
    rw [show a*z+t-(a*w+t) = a*(z-w) by ring, show b*z+u-(b*w+u) = b*(z-w) by ring,
      norm_mul, norm_mul, ha, hb]
    simp
