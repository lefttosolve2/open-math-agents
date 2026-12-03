import OMAStatements.S_mo_208230

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_208230.main := by
  intro α _ μ f s hmeas hdisj heq
  calc
    μ s + μ s = μ s + μ (f ⁻¹' s) := by rw [heq]
    _ = μ (s ∪ f ⁻¹' s) := (measure_union hdisj hmeas).symm
    _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
