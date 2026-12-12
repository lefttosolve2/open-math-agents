import OMAStatements.S_mse_284663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_284663.main := by
  rw [Metric.uniformContinuous_iff]
  push_neg
  refine ⟨1, one_pos, fun δ hδ => ⟨Real.log (2 / δ) + δ / 2, Real.log (2 / δ), ?_, ?_⟩⟩
  · rw [Real.dist_eq, show Real.log (2 / δ) + δ / 2 - Real.log (2 / δ) = δ / 2 by ring,
      abs_of_pos (half_pos hδ)]
    linarith
  · have hp : 0 < 2 / δ := div_pos two_pos hδ
    rw [Real.dist_eq, Real.exp_add, Real.exp_log hp]
    have h := Real.add_one_le_exp (δ / 2)
    have hδ' : δ ≠ 0 := hδ.ne'
    have e : 2 / δ * (δ / 2) = 1 := by
      first
      | (field_simp; done)
      | (field_simp; ring)
    have key : 1 ≤ 2 / δ * Real.exp (δ / 2) - 2 / δ := by
      nlinarith [mul_le_mul_of_nonneg_left h hp.le]
    exact le_trans key (le_abs_self _)
