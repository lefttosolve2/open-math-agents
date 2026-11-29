import OMAStatements.S_mo_421717
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  rcases hb with rfl | rfl
  · refine ⟨fun h => ?_, fun h => absurd h (by norm_num)⟩
    exfalso
    have e : (X ^ 2 + C a * X + C 0 : ℚ[X]) = X * (X + C a) := by
      rw [C_0]; ring
    rcases h.isUnit_or_isUnit e with h1 | h1
    · exact not_isUnit_X h1
    · exact not_isUnit_X_add_C a h1
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    have e : (X ^ 2 + C a * X + C 1 : ℚ[X]) = C 1 * X ^ 2 + C a * X + C 1 := by
      rw [C_1]; ring
    rw [e]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_quadratic one_ne_zero]; decide
    · intro x hx
      rw [IsRoot.def] at hx
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
      rcases ha with rfl | rfl
      · nlinarith [sq_nonneg x]
      · nlinarith [sq_nonneg x, sq_nonneg (x + 1)]
