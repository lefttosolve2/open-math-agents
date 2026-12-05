import OMAStatements.S_mo_208230

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_208230.main := by
  intro α _ μ f s hm hd hi
  calc
    μ s + μ s = μ (s ∪ f ⁻¹' s) := by rw [measure_union hd hm, hi]
    _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)