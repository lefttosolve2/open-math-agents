import OMAStatements.S_mo_72801

open OMA.S_mo_72801

theorem OMA.solution : type_of% @OMA.S_mo_72801.main := by
  intro x₁ x₂ y₁ y₂ hxx hxy
  have hx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxx
  have hx' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hxx.symm
  refine ⟨?_, ?_, ?_, ?_, sub_ne_zero.mpr hxy⟩ <;>
    field_simp [hx, hx'] <;> ring
