import OMAStatements.S_mo_86981

open Matrix OMA.S_mo_86981

theorem OMA.solution : type_of% @OMA.S_mo_86981.main := by
  intro n V
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_eq_zero, linearIndependent_cols_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  · intro C
    rw [det_mul, det_blockDiagonal, abs_mul, Finset.abs_prod]
  · intro U hU
    rw [det_mul, abs_mul]
    change |((Int.castRingHom ℝ).mapMatrix U).det| * |V.det| = _
    rw [← RingHom.map_det]
    have hr : |(U.det : ℝ)| = 1 := by
      rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
    rw [show (Int.castRingHom ℝ) U.det = (U.det : ℝ) from rfl, hr, one_mul]
