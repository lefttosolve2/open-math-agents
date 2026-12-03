import OMAStatements.S_mo_254545

namespace OMA.P_mo_254545

open OMA.S_mo_254545

theorem solution : ∀ a τ ξ : ℝ, a < 0 →
    (τ^2-a*ξ^2=0 → τ=0 ∧ ξ=0) ∧ (τ^2-(1:ℝ)*τ^2=0) := by
  intro a τ ξ ha
  refine ⟨fun h => ?_, by ring⟩
  have hτ : τ ^ 2 = 0 := by nlinarith [sq_nonneg τ, sq_nonneg ξ]
  have hξ : ξ ^ 2 = 0 := by nlinarith [sq_nonneg τ, sq_nonneg ξ]
  exact ⟨sq_eq_zero_iff.mp hτ, sq_eq_zero_iff.mp hξ⟩

end OMA.P_mo_254545

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := OMA.P_mo_254545.solution
