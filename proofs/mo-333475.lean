import OMAStatements.S_mo_333475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333475.main := by
  intro a b h
  by_cases hb : b = 0
  · subst b
    simpa using h
  · exfalso
    apply irrational_sqrt_two
    refine ⟨-a / b, ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hb : (b : ℝ) ≠ 0)).2
    linarith [mul_comm (b : ℝ) (Real.sqrt 2)]
