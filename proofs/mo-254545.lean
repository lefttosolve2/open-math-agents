import OMAStatements.S_mo_254545
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  refine ⟨fun h => ?_, by ring⟩
  have h1 : τ ^ 2 = 0 := by nlinarith [sq_nonneg τ, sq_nonneg ξ, mul_nonneg (neg_nonneg.mpr ha.le) (sq_nonneg ξ)]
  have h2 : a * ξ ^ 2 = 0 := by nlinarith
  refine ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1, ?_⟩
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h ha.ne
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
