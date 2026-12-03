import OMAStatements.S_mo_440451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have h : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hab)
    linarith
  · push_cast
    simp
