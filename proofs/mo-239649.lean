import OMAStatements.S_mo_239649

namespace OMA.P_mo_239649
open OMA.S_mo_239649

theorem solution : ∀ (f g z : ℂ), g ≠ 0 →
    Complex.normSq (f / g - z) /
      ((1 + Complex.normSq (f / g)) * (1 + Complex.normSq z)) =
    Complex.normSq (f - z*g) /
      ((Complex.normSq f + Complex.normSq g) * (1 + Complex.normSq z)) := by
  intro f g z hg
  have h1 : f / g - z = (f - z * g) / g := by field_simp [hg]
  rw [h1, map_div₀, map_div₀]
  have hgn : Complex.normSq g ≠ 0 := (Complex.normSq_pos.mpr hg).ne'
  field_simp [hgn]
  ring

end OMA.P_mo_239649

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := OMA.P_mo_239649.solution
