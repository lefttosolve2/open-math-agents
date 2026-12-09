import OMAStatements.S_mo_286515
import Mathlib

open OMA.S_mo_286515

-- Problem: On a family of polynomials
-- Upstream: formal-conjectures statements/mo-286515.lean:0 (declaration main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  constructor
  · have hc : ContinuousOn (F k) (Set.Icc 1 2) := by
      unfold F; fun_prop
    have h1 : F k 1 = -1 := by simp [F]; norm_num
    have h2 : F k 2 = 1 := by simp only [F]; ring
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2) hc
      (show (0:ℝ) ∈ Set.Ioo (F k 1) (F k 2) by
        rw [h1, h2]; norm_num)
    exact ⟨x, hx.1, hx.2, hfx⟩
  · have hc : ContinuousOn (G k) (Set.Icc 1 2) := by
      unfold G; fun_prop
    have h1 : G k 1 = -1 := by simp [G]; norm_num
    have h2 : G k 2 = 4 * 2 ^ k - 1 := by simp only [G]; ring
    have hk : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2) hc
      (show (0:ℝ) ∈ Set.Ioo (G k 1) (G k 2) by
        rw [h1, h2]; constructor <;> linarith)
    exact ⟨x, hx.1, hx.2, hfx⟩

