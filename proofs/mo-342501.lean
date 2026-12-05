import OMAStatements.S_mo_342501
open OMA.S_mo_342501
namespace OMAAux_S_mo_342501

theorem main_aux : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : E →L[ℝ] ℝ), Function.Surjective f →
  ∃ g : ℝ →L[ℝ] E, Function.RightInverse g f ∧ UniformContinuous g  := by
  intro E _ _ f hf
  obtain ⟨e, he⟩ := hf 1
  refine ⟨ContinuousLinearMap.toSpanSingleton ℝ e, fun r => ?_, ContinuousLinearMap.uniformContinuous _⟩
  rw [ContinuousLinearMap.toSpanSingleton_apply, map_smul, he]
  simp
end OMAAux_S_mo_342501

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by exact @OMAAux_S_mo_342501.main_aux
