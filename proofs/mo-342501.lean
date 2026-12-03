import OMAStatements.S_mo_342501

namespace OMA.P_mo_342501
open OMA.S_mo_342501

theorem solution : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : E →L[ℝ] ℝ), Function.Surjective f →
  ∃ g : ℝ →L[ℝ] E, Function.RightInverse g f ∧ UniformContinuous g := by
  intro E _ _ f hf
  obtain ⟨v, hv⟩ := hf 1
  refine ⟨ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v, ?_, ?_⟩
  · intro r
    simp [hv]
  · exact ContinuousLinearMap.uniformContinuous _

end OMA.P_mo_342501

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := OMA.P_mo_342501.solution
