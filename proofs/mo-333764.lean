import OMAStatements.S_mo_333764

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_333764.main := by
  intro n hn
  rcases hn with rfl | rfl
  · refine ⟨X, -X, 1, by simp, ?_⟩
    ring
  · refine ⟨-(6 * X ^ 2), 1 + 6 * X ^ 3, 1 - 6 * X ^ 3, ?_, ?_⟩
    · rw [Polynomial.natDegree_neg,
        Polynomial.natDegree_mul (by norm_num) (pow_ne_zero _ Polynomial.X_ne_zero)]
      simp
    · ring
