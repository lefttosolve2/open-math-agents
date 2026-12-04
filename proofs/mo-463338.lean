import OMAStatements.S_mo_463338
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_463338.main := by
  intro n d hnd v
  let S := Submodule.span ℝ (Set.range v)
  have hsub : {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} ⊆ (S : Set (Fin d → ℝ)) := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := hx.2
    apply Submodule.sum_mem
    intro i hi
    exact S.smul_mem (c i) (Submodule.subset_span ⟨i, rfl⟩)
  have hsne : S ≠ ⊤ := by
    intro ht
    have hc := finrank_le_of_span_eq_top ht
    simp at hc
    omega
  constructor
  · by_contra h
    have hnon := Set.nonempty_iff_ne_empty.mpr h
    have hspan := hnon.mono (interior_mono hsub)
    exact hsne (S.eq_top_of_nonempty_interior' hspan)
  · exact measure_mono_null hsub (Measure.addHaar_submodule volume S hsne)