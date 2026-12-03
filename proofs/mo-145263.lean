import OMAStatements.S_mo_145263

theorem OMA.solution : type_of% @OMA.S_mo_145263.main := by
  intro p q hp hq hp3 hpq hgap
  have hpo : p % 2 = 1 := by
    by_contra h0
    have := hp.eq_one_or_self_of_dvd 2 (by omega)
    omega
  have hqo : q % 2 = 1 := by
    by_contra h0
    have := hq.eq_one_or_self_of_dvd 2 (by omega)
    omega
  set m := (p + q) / 2 with hm
  have hm2 : p + q = 2 * m := by omega
  have hmp : ¬ m.Prime := hgap m (by omega) (by omega)
  have hm1 : 2 ≤ m := by omega
  obtain ⟨r, k, hr, hk, hrk⟩ : ∃ r k, 2 ≤ r ∧ 2 ≤ k ∧ m = r * k := by
    have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    refine ⟨m.minFac, k, hmf.two_le, ?_, hk⟩
    by_contra hk2
    interval_cases k
    · omega
    · rw [mul_one] at hk; rw [← hk] at hmf; exact hmp hmf
  have key : (p + q).primeFactorsList.length = ArithmeticFunction.cardFactors (p + q) :=
    ArithmeticFunction.cardFactors_apply.symm
  rw [key, hm2, hrk, ← mul_assoc, ArithmeticFunction.cardFactors_mul (by omega) (by omega),
    ArithmeticFunction.cardFactors_mul (by omega) (by omega)]
  have h1 : 0 < ArithmeticFunction.cardFactors 2 := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
  have h2 : 0 < ArithmeticFunction.cardFactors r := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
  have h3 : 0 < ArithmeticFunction.cardFactors k := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
  omega
