import OMAStatements.S_mo_152194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_152194.main := by
  intro a ha
  refine ⟨fun k hk => ?_, ⟨1, one_ne_zero, by simp⟩, ?_⟩
  · rw [abs_mul]
    have h1 : (1:ℝ) ≤ |(k:ℝ)| := by
      have h0 := Int.one_le_abs hk
      exact_mod_cast h0
    exact le_mul_of_one_le_left (abs_nonneg a) h1
  · have h2 : |a| ≠ 0 := abs_ne_zero.mpr ha
    field_simp
