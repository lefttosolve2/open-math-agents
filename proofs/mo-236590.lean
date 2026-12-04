import OMAStatements.S_mo_236590

namespace OMA.P_mo_236590
open OMA.S_mo_236590

theorem solution : ∀ (K : Type) [Field K] (c₀ c₁ c₂ c₃ u v : K), u ≠ 0 →
    ((v / u ^ 2) ^ 2 = (1 / u) * (c₀ + c₁ / u + c₂ / u ^ 2 + c₃ / u ^ 3) ↔
      v ^ 2 = c₀ * u ^ 3 + c₁ * u ^ 2 + c₂ * u + c₃) := by
  intro K _ c₀ c₁ c₂ c₃ u v hu
  constructor <;> intro h
  · field_simp [hu] at h
    linear_combination h
  · field_simp [hu]
    linear_combination h

end OMA.P_mo_236590

theorem OMA.solution : type_of% @OMA.S_mo_236590.main := OMA.P_mo_236590.solution
