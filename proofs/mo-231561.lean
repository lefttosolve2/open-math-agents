import OMAStatements.S_mo_231561

namespace OMA.P_mo_231561
open OMA.S_mo_231561

theorem solution : ∀ (K : Type*) [Field K], (2 : K) ≠ 0 →
    ((∃ u : K, u^2 = -3) ↔ ∃ v : K, v^2+v+1 = 0) := by
  intro K _ h2
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u - 1) / 2, ?_⟩
    field_simp [h2]
    linear_combination hu
  · rintro ⟨v, hv⟩
    refine ⟨2 * v + 1, ?_⟩
    linear_combination 4 * hv

end OMA.P_mo_231561

theorem OMA.solution : type_of% @OMA.S_mo_231561.main := OMA.P_mo_231561.solution
