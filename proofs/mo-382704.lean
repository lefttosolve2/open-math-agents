import OMAStatements.S_mo_382704
import Mathlib

/-!
Each conjunct is a direct evaluation: X evaluates to its argument, so the
constant map 0 sends every point into the zero locus of X, and the complex
line has dimension one over itself.
-/

theorem OMA.solution : type_of% @OMA.S_mo_382704.main := by
  refine ⟨Polynomial.eval_X, ?_, Set.eq_univ_of_forall fun _ => Polynomial.eval_X,
    Module.finrank_self ℂ⟩
  rw [Polynomial.eval_X]
  exact one_ne_zero
