import OMAStatements.S_mo_300842

namespace OMA.P_mo_300842

theorem solution : type_of% @OMA.S_mo_300842.main :=
  ⟨MeasureTheory.Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1),
    inferInstance, fun _ => MeasureTheory.Measure.infinitePi_map_restrict _⟩

end OMA.P_mo_300842

theorem OMA.solution : type_of% @OMA.S_mo_300842.main :=
  OMA.P_mo_300842.solution
