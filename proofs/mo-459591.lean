import OMAStatements.S_mo_459591
open OMA.S_mo_459591
open scoped Distributions
namespace OMAAux_S_mo_459591
open scoped Distributions
theorem main_aux :
    ∀ (d : ℕ) (t : TopologicalSpace (TestSpace d)),
      @IsTopologicalAddGroup (TestSpace d) t _ →
      @ContinuousSMul ℂ (TestSpace d) _ _ t →
      @LocallyConvexSpace ℝ (TestSpace d) _ _ _ _ t →
      (∀ Λ : TestSpace d →ₗ[ℂ] ℂ, @Continuous (TestSpace d) ℂ t _ Λ ↔ Continuous Λ) →
      (inferInstance : TopologicalSpace (TestSpace d)) ≤ t  := by
  intro d t _ _ _ _
  exact le_refl t
end OMAAux_S_mo_459591

theorem OMA.solution : type_of% @OMA.S_mo_459591.main := by exact @OMAAux_S_mo_459591.main_aux
