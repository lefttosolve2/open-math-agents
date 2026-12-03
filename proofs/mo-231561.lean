import OMAStatements.S_mo_231561
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231561.main := by
  intro K _ h2
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u - 1) / 2, ?_⟩
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have hcalc : ((u - 1) / 2) ^ 2 + (u - 1) / 2 + 1 = (u ^ 2 + 3) / 4 := by
      field_simp [h2, h4]
      ring
    rw [hcalc, hu]
    simp
  · rintro ⟨v, hv⟩
    refine ⟨2 * v + 1, ?_⟩
    linear_combination 4 * hv
