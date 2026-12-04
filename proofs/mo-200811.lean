import OMAStatements.S_mo_200811
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_200811.main := by
  intro Ω _ μ _ Z hZ m hm
  have hnn : 0 ≤ᵐ[μ] fun ω => (Z ω : ℝ) := Filter.Eventually.of_forall fun ω => Nat.cast_nonneg _
  have h := mul_meas_ge_le_integral_of_nonneg hnn hZ m
  rw [le_div_iff₀ hm, mul_comm]
  exact h
