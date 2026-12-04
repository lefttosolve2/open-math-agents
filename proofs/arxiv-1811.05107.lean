import OMAStatements.S_arxiv_1811_05107

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05107.main := by
  intro K _ _ P Y h₀ h
  apply PowerSeries.ext
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa only [coeff_zero_C] using h₀
    | succ n =>
      have hprod :
          coeff n ((Y - C P) * OMA.S_arxiv_1811_05107.spectralDerivative Y) = 0 := by
        rw [coeff_mul]
        apply Finset.sum_eq_zero
        intro p hp
        have hle : p.1 ≤ n := by
          rw [← Finset.mem_antidiagonal.mp hp]
          exact Nat.le_add_right p.1 p.2
        rw [map_sub, ih p.1 (Nat.lt_succ_of_le hle), sub_self, zero_mul]
      have hshift : coeff n (X * derivative (PowerSeries K) Y) = 0 := by
        cases n with
        | zero => exact coeff_zero_X_mul _
        | succ k =>
          rw [coeff_succ_X_mul, coeff_derivative, ih (k + 1) (Nat.lt_succ_self _),
            coeff_C_of_ne_zero (Nat.succ_ne_zero _), zero_mul]
      have heq := congrArg (fun F => coeff n F) h
      simp only [map_sub, coeff_C_mul, hshift, hprod, mul_zero, sub_zero,
        coeff_derivative] at heq
      have hscalar : ((n : PowerSeries K) + 1) ≠ 0 := by
        rw [← Nat.cast_succ]
        intro hz
        have hK : (n.succ : K) = 0 := by
          simpa only [map_natCast, map_zero] using congrArg (constantCoeff (R := K)) hz
        exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hK
      rw [coeff_C_of_ne_zero (Nat.succ_ne_zero _)]
      exact (mul_eq_zero.mp heq).resolve_right hscalar
