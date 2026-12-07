import OMAStatements.S_mo_34968
import Mathlib

/-!
# Proof of MO 34968: Two-point packing under an average squared norm constraint

1. By the parallelogram law `‖x + y‖^2 + ‖x - y‖^2 = 2 * (‖x‖^2 + ‖y‖^2)`,
   `(‖x‖^2 + ‖y‖^2) / 2 ≤ 1` forces `‖x - y‖^2 ≤ 4`, hence `‖x - y‖ ≤ 2`.
2. `(1, -1)` attains `‖x - y‖ = 2` on `ℝ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  constructor
  · intro E _ _ x y havg
    have hpar := parallelogram_law_with_norm ℝ x y
    have hsq_nonneg : 0 ≤ ‖x + y‖ ^ 2 := sq_nonneg _
    have hnorm_nonneg : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith
  · exact ⟨1, -1, by norm_num, by norm_num⟩
