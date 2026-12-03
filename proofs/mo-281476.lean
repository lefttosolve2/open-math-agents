import OMAStatements.S_mo_281476

namespace OMA.P_mo_281476

open OMA.S_mo_281476

theorem solution : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E),
    ‖(⊥ : Submodule ℝ E).starProjection x‖ = 0 ∧
    ‖(⊤ : Submodule ℝ E).starProjection x‖ = ‖x‖ := by
  intro E _ _ _ x
  constructor
  · have hmem : (⊥ : Submodule ℝ E).starProjection x ∈ (⊥ : Submodule ℝ E) :=
      Submodule.starProjection_apply_mem (⊥ : Submodule ℝ E) x
    rw [Submodule.mem_bot] at hmem
    rw [hmem, norm_zero]
  · have heq : (⊤ : Submodule ℝ E).starProjection x = x :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_top)
    rw [heq]

end OMA.P_mo_281476

theorem OMA.solution : type_of% @OMA.S_mo_281476.main := OMA.P_mo_281476.solution
