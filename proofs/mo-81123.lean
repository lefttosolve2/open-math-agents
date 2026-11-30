import OMAStatements.S_mo_81123

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  classical
  intro G _ _
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨n, d, e, fun i => Nat.pos_of_ne_zero (hd i).out, fun a => ?_⟩
  have ha : (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a).det ≠ 0 ↔ IsUnit a := by
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff,
      ← LinearMap.isUnit_iff_ker_eq_bot, Algebra.lmul_isUnit_iff]
  have heq : IsUnit a ↔ ∀ i, (e a i).det ≠ 0 := by
    rw [← isUnit_map_iff e a]
    simp only [Pi.isUnit_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [← not_ne_iff]
  exact not_congr (ha.trans heq) |>.trans (by push Not; rfl)
