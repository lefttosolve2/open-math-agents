import OMAStatements.S_mo_338752
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_338752.main := fun a b t u ha hb => ⟨⟨fun h => by
      have h0 := h 0
      simp only [mul_zero, zero_add] at h0
      linear_combination h0, fun h z => by linear_combination h⟩,
  fun ha1 h => by
    have h1 : (1 - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    have hz : t / (1 - a) * (1 - a) = t := div_mul_cancel₀ t h1
    refine ⟨t / (1 - a), ?_, ?_⟩
    · linear_combination (-1 : ℂ) * hz
    · apply mul_right_cancel₀ h1
      linear_combination (b - 1) * hz - h,
  fun z w => ⟨by
      rw [dist_eq_norm, dist_eq_norm]
      have e : a * z + t - (a * w + t) = a * (z - w) := by ring
      rw [e, norm_mul, ha, one_mul], by
      rw [dist_eq_norm, dist_eq_norm]
      have e : b * z + u - (b * w + u) = b * (z - w) := by ring
      rw [e, norm_mul, hb, one_mul]⟩⟩
