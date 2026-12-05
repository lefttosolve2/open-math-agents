import OMAStatements.S_mo_208230

namespace OMA.P_mo_208230

open MeasureTheory

theorem solution : type_of% @OMA.S_mo_208230.main := by
  intro α _ μ f s hmeas hdisj hpre
  calc μ s + μ s = μ s + μ (f ⁻¹' s) := by rw [hpre]
    _ = μ (s ∪ f ⁻¹' s) := (measure_union hdisj hmeas).symm
    _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)

end OMA.P_mo_208230

theorem OMA.solution : type_of% @OMA.S_mo_208230.main :=
  OMA.P_mo_208230.solution
