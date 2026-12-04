import OMAStatements.S_mo_208230

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_208230.main := by
  intro α _ μ f s hmeasurable hdisjoint hmeasure
  calc
    μ s + μ s = μ (s ∪ f ⁻¹' s) := by
      rw [measure_union hdisjoint hmeasurable, hmeasure]
    _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
