import OMAStatements.S_mo_482125
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

-- Problem: a Riccati equation for a Laplace transform (MathOverflow 482125)
-- Upstream: formal-conjectures statements/mo-482125.lean (declaration OMA.S_mo_482125.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Counterexample with c = 1: L(θ) = (1 + θ)⁻¹, L'(θ) = -(1 + θ)⁻², and
-- (1 + θ)² · (L² - (2 + θ) L - θ L' + 1) = 1 - (2 + θ)(1 + θ) + θ + (1 + θ)² = 0.

namespace OMA.P482125

theorem hasDeriv (θ : ℝ) (h : 1 + θ ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-1 / (1 + θ) ^ 2) θ := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 θ := (hasDerivAt_id θ).const_add 1
  exact h1.inv h

end OMA.P482125

open OMA.P482125 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro h
  apply h 1 one_pos
  refine ⟨fun t => (1 + t)⁻¹, ?_, by norm_num, ?_⟩
  · intro θ hθ
    have hne : 1 + θ ≠ 0 := by
      have : 0 < 1 + θ := by linarith
      exact ne_of_gt this
    refine ⟨(hasDeriv θ hne).differentiableAt, ?_⟩
    rw [(hasDeriv θ hne).deriv]
    field_simp
    ring
  · rw [(hasDeriv 0 (by norm_num)).deriv]
    norm_num
