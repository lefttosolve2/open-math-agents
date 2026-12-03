import OMAStatements.S_mo_239649

open OMA.S_mo_239649

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have hsub : f / g - z = (f - z * g) / g := by
    field_simp [hg]
  rw [hsub, Complex.normSq_div, Complex.normSq_div]
  have hgn : Complex.normSq g ≠ 0 := (Complex.normSq_pos.mpr hg).ne'
  field_simp [hgn]
  ring
