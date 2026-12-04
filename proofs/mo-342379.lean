import OMAStatements.S_mo_342379
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by
  intro ε a b c d hε0 hε1 h1 h2 h3 h4
  have hac : 1 - ε ≤ |a * c| := by
    have := (abs_le.mp h1).2
    have := le_abs_self (a * c)
    linarith
  have hbd : 1 - ε ≤ |b * d| := by
    have := (abs_le.mp h4).2
    have := le_abs_self (b * d)
    linarith
  have hprod1 : (1 - ε) ^ 2 ≤ |a * c| * |b * d| := by
    nlinarith [abs_nonneg (a * c), abs_nonneg (b * d)]
  have hprod2 : |a * d| * |b * c| ≤ ε ^ 2 := by
    nlinarith [abs_nonneg (a * d), abs_nonneg (b * c)]
  have heq : |a * c| * |b * d| = |a * d| * |b * c| := by
    rw [← abs_mul, ← abs_mul]; congr 1; ring
  nlinarith
