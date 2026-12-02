import OMAStatements.S_mo_366081

open OMA.S_mo_366081 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_366081.main := by
  intro m n hn
  have hlin : (((1 - X) * C (1 / 2)) : ℝ[X]).natDegree ≤ 1 := by
    apply natDegree_mul_le.trans
    simpa using natDegree_sub_le (1 : ℝ[X]) X
  have hdeg : (legendre n).natDegree ≤ n := by
    refine natDegree_comp_le.trans ?_
    have hmap : ((shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree ≤ n := by
      simpa only [natDegree_shiftedLegendre] using
        (natDegree_map_le (p := shiftedLegendre n) (f := Int.castRingHom ℝ))
    exact (Nat.mul_le_mul hmap hlin).trans_eq (mul_one n)
  simp [ferrers, iterate_derivative_eq_zero (hdeg.trans_lt hn)]
