import OMAStatements.S_mo_152194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_152194.main := by
  intro a ha
  refine ⟨fun k hk => ?_, ⟨1, one_ne_zero, by simp⟩, ?_⟩
  · rw [abs_mul]
    have : (1:ℝ) ≤ |(k:ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    nlinarith [abs_nonneg a]
  · have : |a| ≠ 0 := abs_ne_zero.mpr ha
    field_simp
