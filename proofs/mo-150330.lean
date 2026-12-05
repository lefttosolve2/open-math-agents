import OMAStatements.S_mo_150330
import Mathlib

-- Problem: Integral values of rational map
-- Upstream: formal-conjectures statements/mo-150330.lean:0 (declaration OMA.S_mo_150330.main)
-- Credit: @Yh3Gt6Cg5Da2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_150330.main := by
  intro t
  have hden_pos : 0 < (2 * t ^ 2 + 3 : ℚ) := by
    nlinarith [sq_nonneg t]
  have hnum_pos : 0 < (t ^ 2 + 1 : ℚ) := by
    nlinarith [sq_nonneg t]
  have hpos : 0 < (t ^ 2 + 1) / (2 * t ^ 2 + 3) := by
    exact div_pos hnum_pos hden_pos
  have hlt : (t ^ 2 + 1) / (2 * t ^ 2 + 3) < 1 := by
    rw [div_lt_iff₀ hden_pos]
    nlinarith [sq_nonneg t]
  refine ⟨hpos, hlt, ?_⟩
  intro z hz
  -- hz : (t ^ 2 + 1) / (2 * t ^ 2 + 3) = ↑z, goal: False
  have hz0 : 0 < (z : ℚ) := by
    rw [← hz]
    exact hpos
  have hz1 : (z : ℚ) < 1 := by
    rw [← hz]
    exact hlt
  have hzi0 : (0 : ℤ) < z := by
    exact_mod_cast hz0
  have hzi1 : z < (1 : ℤ) := by
    exact_mod_cast hz1
  omega
