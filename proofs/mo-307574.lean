import OMAStatements.S_mo_307574

open OMA.S_mo_307574
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_307574.main := by
  intro n k s p _ A U _ _
  let R := residual A U
  let T := correction p A U
  -- Project the residual onto the range and choose weights that give that projection.
  obtain ⟨W, hW⟩ := T.range.starProjection_apply_mem R
  have orth (v : Table n s) (hv : v ∈ T.range) : ⟪R - T W, v⟫_ℝ = 0 := by
    rw [hW]
    exact T.range.starProjection_inner_eq_zero R v hv
  have pyth (B : Fin n → Term k p → ℝ) :
      ‖R - T B‖ ^ 2 = ‖R - T W‖ ^ 2 + ‖T W - T B‖ ^ 2 := by
    have hsplit : R - T W + (T W - T B) = R - T B := by abel
    rw [← hsplit]
    simpa only [pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_real (orth _ (T.range.sub_mem ⟨W, rfl⟩ ⟨B, rfl⟩))
  refine ⟨W, fun B => orth _ ⟨B, rfl⟩, pyth, ?_⟩
  change ‖R - T W‖ < ‖R‖ ↔ T W ≠ 0
  constructor
  · intro h hzero
    simp [hzero] at h
  · intro h
    have hz := pyth 0
    simp only [map_zero, sub_zero] at hz
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    nlinarith only [hz, sq_pos_of_pos (norm_pos_iff.mpr h)]
