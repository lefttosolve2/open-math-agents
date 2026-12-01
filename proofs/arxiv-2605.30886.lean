import OMAStatements.S_arxiv_2605_30886

open Matrix

private lemma trace_mul_nonneg_of_posSemidef {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨m, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [hw, Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  simpa using hA.dotProduct_mulVec_nonneg (w i)

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30886.main := by
  intro n Q v eig c _ hv hQv hQ hc
  have upper (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) :
      (Q * S).trace ≤ eig * S.trace := by
    have h := trace_mul_nonneg_of_posSemidef hQ hS
    simpa only [sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg] using h
  by_cases hEig : 0 < eig
  · simp only [hEig, if_true]
    have htrace : (c • vecMulVec v v).trace = c := by simp [hv]
    have hvalue : (Q * (c • vecMulVec v v)).trace = eig * c := by
      rw [Matrix.mul_smul, Matrix.mul_vecMulVec, hQv, Matrix.smul_vecMulVec,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_vecMulVec, hv]
      simp [mul_comm]
    have hrank : (vecMulVec v v).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star v
    refine ⟨hrank.smul hc, htrace.le, fun S hS hSc => ?_, fun _ => htrace⟩
    rw [hvalue]
    exact (upper S hS).trans (mul_le_mul_of_nonneg_left hSc hEig.le)
  · simp only [hEig, if_false, Matrix.trace_zero, mul_zero, false_implies, and_true]
    refine ⟨Matrix.PosSemidef.zero, hc, fun S hS _ => ?_⟩
    exact (upper S hS).trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hEig) hS.trace_nonneg)
