import OMAStatements.S_arxiv_1811_05107

open PowerSeries OMA.S_arxiv_1811_05107

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05107.main := by
  intro K _ _ P Y h₀ hEquation
  apply PowerSeries.ext
  intro n
  refine Nat.case_strong_induction_on n (p := fun m => coeff m Y = coeff m (C P)) ?_ ?_
  · exact h₀.trans (coeff_zero_C P).symm
  · intro n ih
    have hProduct : coeff n ((Y - C P) * spectralDerivative Y) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [map_sub, ih p.1 (Finset.HasAntidiagonal.antidiagonal.fst_le hp), sub_self, zero_mul]
    have hCorrection :
        coeff n (C (X * derivative K P) * (X * derivative (PowerSeries K) Y)) = 0 := by
      rw [coeff_C_mul]
      cases n with
      | zero => rw [coeff_zero_X_mul, mul_zero]
      | succ m =>
        rw [coeff_succ_X_mul, coeff_derivative, ih (m + 1) (Nat.le_refl _),
          coeff_succ_C, zero_mul, mul_zero]
    have hCoefficient := congrArg (coeff n) hEquation
    rw [map_sub, hCorrection, sub_zero, coeff_C_mul, hProduct, mul_zero,
      coeff_derivative] at hCoefficient
    have hScalar : (n : PowerSeries K) + 1 ≠ 0 := by
      intro h
      have hCast : ((n : K) + 1) = 0 := by
        simpa only [map_add, map_natCast, map_one, map_zero] using
          congrArg (constantCoeff (R := K)) h
      exact (Nat.cast_ne_zero.mpr n.succ_ne_zero) (by simpa only [Nat.cast_succ] using hCast)
    rw [coeff_succ_C]
    exact (mul_eq_zero.mp hCoefficient).resolve_right hScalar
