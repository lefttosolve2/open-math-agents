import OMAStatements.S_mo_338752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338752.main := by
  intro a b t u ha hb
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have h0 := h 0
    linear_combination h0
  · intro h z
    linear_combination h
  · intro ha1 h
    have hne : (1 : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    refine ⟨t / (1 - a), ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      linear_combination -h
  · intro z w
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm, dist_eq_norm]
      have e : a * z + t - (a * w + t) = a * (z - w) := by ring
      rw [e, norm_mul, ha, one_mul]
    · rw [dist_eq_norm, dist_eq_norm]
      have e : b * z + u - (b * w + u) = b * (z - w) := by ring
      rw [e, norm_mul, hb, one_mul]
