import OMAStatements.S_mo_333475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333475.main := by
  intro a b h
  have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨h, rfl⟩
  · exfalso
    have : Real.sqrt 2 = ((-a / b : ℚ) : ℝ) := by
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      push_cast
      field_simp
      linarith
    exact hirr ⟨-a / b, this.symm⟩
