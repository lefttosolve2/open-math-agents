import OMAStatements.S_mo_236590
open OMA.S_mo_236590
namespace OMAAux_S_mo_236590

theorem main_aux : ∀ (K : Type) [Field K] (c₀ c₁ c₂ c₃ u v : K), u ≠ 0 →
    ((v / u ^ 2) ^ 2 = (1 / u) * (c₀ + c₁ / u + c₂ / u ^ 2 + c₃ / u ^ 3) ↔
      v ^ 2 = c₀ * u ^ 3 + c₁ * u ^ 2 + c₂ * u + c₃)  := by
  intro K _ c0 c1 c2 c3 u v hu
  have e1 : (v / u ^ 2) ^ 2 = v ^ 2 / u ^ 4 := by rw [div_pow, ← pow_mul]
  have e2 : (1 / u) * (c0 + c1 / u + c2 / u ^ 2 + c3 / u ^ 3)
      = (c0 * u ^ 3 + c1 * u ^ 2 + c2 * u + c3) / u ^ 4 := by
    field_simp
  rw [e1, e2, div_left_inj' (pow_ne_zero 4 hu)]
end OMAAux_S_mo_236590

theorem OMA.solution : type_of% @OMA.S_mo_236590.main := by exact @OMAAux_S_mo_236590.main_aux
