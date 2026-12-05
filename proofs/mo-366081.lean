import OMAStatements.S_mo_366081

open OMA.S_mo_366081 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_366081.main := by
  intro m n h
  have hdegree : (legendre n).natDegree ≤ n := by
    unfold legendre
    rw [natDegree_comp]
    have hlin : (((1 : ℝ[X]) - X) * C (1 / 2)).natDegree ≤ 1 := by
      apply natDegree_mul_le.trans
      simpa using (natDegree_sub_le (1 : ℝ[X]) X)
    exact (Nat.mul_le_mul (natDegree_map_le.trans_eq (natDegree_shiftedLegendre n)) hlin).trans
      (by simp)
  have hzero : (derivative^[m]) (legendre n) = 0 :=
    iterate_derivative_eq_zero (hdegree.trans_lt h)
  simp [ferrers, hzero]
