import OMAStatements.S_mo_338752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338752.main := by
  intro a b t u ha hb
  refine ⟨⟨fun h => ?_, fun h z => by linear_combination h⟩, fun ha1 h => ?_, fun z w => ?_⟩
  · have := h 0
    linear_combination this
  · have hne : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    refine ⟨-t / (a - 1), ?_, ?_⟩
    · field_simp; ring
    · field_simp
      linear_combination h
  · constructor
    · rw [dist_eq_norm, dist_eq_norm, show a * z + t - (a * w + t) = a * (z - w) by ring, norm_mul, ha, one_mul]
    · rw [dist_eq_norm, dist_eq_norm, show b * z + u - (b * w + u) = b * (z - w) by ring, norm_mul, hb, one_mul]
