import OMAStatements.S_mo_231561
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231561.main := by
  intro K _ h2
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u - 1) / 2, ?_⟩
    have e : ((u - 1) / 2) ^ 2 + (u - 1) / 2 + 1 = (u ^ 2 + 3) / (2 * 2) := by
      field_simp
      ring
    rw [e, hu]
    simp
  · rintro ⟨v, hv⟩
    exact ⟨2 * v + 1, by linear_combination 4 * hv⟩
