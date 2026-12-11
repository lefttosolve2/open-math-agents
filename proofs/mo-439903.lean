import OMAStatements.S_mo_439903

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_439903.main := by
  constructor
  · intro Ω m m₀ μ _ hm f g hf _ hfg
    exact (condExp_mul_of_stronglyMeasurable_right
      (stronglyMeasurable_condExp (m := m) (μ := μ) (f := g)) hfg hf).symm
  · intro X Y p S T
    ext x
    constructor
    · rintro ⟨⟨x', hx', hx'S⟩, ⟨y', hy', hy'T⟩⟩
      exact ⟨x', hx', hx'S, y', hy'.trans hx'.symm, hy'T⟩
    · rintro ⟨x', hx', hx'S, y', hy', hy'T⟩
      exact ⟨⟨x', hx', hx'S⟩, ⟨y', hy'.trans hx', hy'T⟩⟩
