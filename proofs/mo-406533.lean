import OMAStatements.S_mo_406533

namespace OMA.P_mo_406533

open OMA.S_mo_406533 Matrix

theorem solution : type_of% @OMA.S_mo_406533.main := by
  intro N _ _ a s z
  dsimp only
  let L := lattice N
  let P : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ := z • 1 - L
  let D := Matrix.single a a s
  have hspec : z ∈ spectrum ℝ (L + D) ↔ (P - D).det = 0 := by
    rw [spectrum.mem_iff]
    have heq : algebraMap ℝ (Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) z - (L + D) = P - D := by
      rw [Algebra.algebraMap_eq_smul_one]
      dsimp only [P]
      abel
    rw [heq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rw [hspec]
  -- Rank-1 update determinant: (P - single a a s).det = P.det - s * P.adjugate a a!
  have hdet : (P - D).det = P.det - s * P.adjugate a a := by
    have hrow : P - D = P.updateRow a (P a + (-s) • Pi.single a (1 : ℝ)) := by
      ext u v
      by_cases hu : u = a
      · subst hu
        by_cases hv : v = u
        · subst hv; simp [D, Matrix.single]; ring
        · simp [D, Matrix.single, hv, Ne.symm hv]
      · simp [D, Matrix.single, hu, Ne.symm hu]
    have h1 : (P.updateRow a (Pi.single a (1 : ℝ))).det = P.adjugate a a := by
      rw [Matrix.det_eq_sum_mul_adjugate_row _ a]
      rw [Finset.sum_eq_single a]
      · simp only [Matrix.updateRow_self, Pi.single_eq_same, one_mul]
        rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
        congr 1
        ext u v
        by_cases hu : u = a
        · subst hu; simp
        · simp [hu]
      · intro j _ hja
        simp [Pi.single_eq_of_ne hja]
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul, h1]
    ring
  rw [hdet]

end OMA.P_mo_406533

theorem OMA.solution : type_of% @OMA.S_mo_406533.main :=
  OMA.P_mo_406533.solution
