import OMAStatements.S_mo_366081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366081.main := by
  intro m n hnm
  have hdeg : (OMA.S_mo_366081.legendre n).natDegree < m := by
    unfold OMA.S_mo_366081.legendre
    have h1 : (((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).comp
        ((1 - Polynomial.X) * Polynomial.C (1 / 2))).natDegree
        ≤ ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree
          * ((1 - Polynomial.X) * Polynomial.C (1 / 2 : ℝ)).natDegree :=
      Polynomial.natDegree_comp_le
    have h2 : ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree ≤ n := by
      refine Polynomial.natDegree_map_le.trans ?_
      rw [Polynomial.natDegree_shiftedLegendre]
    have h3 : ((1 - Polynomial.X) * Polynomial.C (1 / 2 : ℝ)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul h2 h3)) (by omega)
  have hzero : ∀ x : ℝ, OMA.S_mo_366081.ferrers m n x = 0 := by
    intro x
    unfold OMA.S_mo_366081.ferrers
    rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero, mul_zero]
  simp [hzero]
