import OMAStatements.S_mo_406533

open Matrix

private lemma det_sub_single_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (a : ι) (s : ℝ) :
    (P - Matrix.single a a s).det = P.det - s * P.adjugate a a := by
  have hmat : P - Matrix.single a a s = P.updateRow a (P a + (-s) • Pi.single a (1 : ℝ)) := by
    ext i j
    by_cases hi : i = a
    · subst hi
      by_cases hj : j = i
      · subst hj
        simp
        ring
      · simp [Ne.symm hj]
    · simp [hi, Ne.symm hi]
  rw [hmat, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
    ← Matrix.adjugate_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_406533.main := by
  intro N _ _ a s z
  dsimp only
  set L := OMA.S_mo_406533.lattice N
  set P : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ := z • 1 - L
  set D := Matrix.single a a s
  have hsub : algebraMap ℝ (Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) z - (L + D) =
      P - D := by
    rw [Algebra.algebraMap_eq_smul_one, sub_add_eq_sub_sub]
  rw [spectrum.mem_iff, hsub, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_sub_single_diag]
