import OMAStatements.S_mo_152194
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_152194.main := by
  intro a ha
  refine ⟨?_, ⟨1, by omega, by simp⟩, ?_⟩
  · intro k hk
    rw [abs_mul]
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast this
    have ha0 : 0 ≤ |a| := abs_nonneg a
    nlinarith
  · have ha0 : |a| ≠ 0 := abs_ne_zero.mpr ha
    field_simp [ha0]
