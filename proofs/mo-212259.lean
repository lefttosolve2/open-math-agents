import OMAStatements.S_mo_212259

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  constructor
  · intro x y h
    have hxy : x-y ≠ 0 := sub_ne_zero.mpr h
    field_simp
    <;> ring
  · simp