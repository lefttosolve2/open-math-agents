import OMAStatements.S_mo_254545
open OMA.S_mo_254545
namespace OMAAux_S_mo_254545

theorem main_aux : ∀ a τ ξ : ℝ, a < 0 →
    (τ^2-a*ξ^2=0 → τ=0 ∧ ξ=0) ∧ (τ^2-(1:ℝ)*τ^2=0)  := by
  intro a τ ξ ha
  refine ⟨fun h => ?_, by ring⟩
  have h1 : 0 ≤ (-a) * ξ^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : τ^2 = 0 := by nlinarith [sq_nonneg τ]
  have h3 : (-a) * ξ^2 = 0 := by nlinarith [sq_nonneg τ]
  refine ⟨pow_eq_zero_iff two_ne_zero |>.mp h2, ?_⟩
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · exact pow_eq_zero_iff two_ne_zero |>.mp h
end OMAAux_S_mo_254545

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by exact @OMAAux_S_mo_254545.main_aux
