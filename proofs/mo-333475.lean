import OMAStatements.S_mo_333475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333475.main := by

  intro a b h
  have hb : b = 0 := by
    by_contra hb
    apply irrational_sqrt_two
    refine ⟨-a / b, ?_⟩
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linarith
  subst hb
  simp at h
  exact ⟨by exact_mod_cast h, rfl⟩
