import OMAStatements.S_mo_440451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have h : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hab)
      exact_mod_cast h1
    linarith
  · intro a
    push_cast
    simp
