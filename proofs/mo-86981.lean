import OMAStatements.S_mo_86981

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_86981.main := by
  intro n V
  refine ⟨?_, ?_, ?_⟩
  · simp [linearIndependent_cols_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  · intro C
    rw [det_mul, det_blockDiagonal, abs_mul, Finset.abs_prod]
  · intro U hU
    have hdet : |(U.map (Int.castRingHom ℝ)).det| = 1 := by
      change |((Int.castRingHom ℝ).mapMatrix U).det| = 1
      rw [← RingHom.map_det]
      rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
    rw [det_mul, abs_mul, hdet, one_mul]
