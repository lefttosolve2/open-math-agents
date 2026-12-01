import OMAStatements.S_mo_220631

open Polynomial

private lemma rat_pow_fac_ne {a : ℕ} : (2 : ℚ) ^ a * (a.factorial : ℚ) ≠ 0 :=
  mul_ne_zero (pow_ne_zero a two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))

private lemma iter_deriv_add (m : ℕ) (p q : ℚ[X]) :
    derivative^[m] (p + q) = derivative^[m] p + derivative^[m] q := by
  induction m generalizing p q with
  | zero => simp
  | succ m ih => simp [Function.iterate_succ_apply, ih]

private lemma legendre_rec (m : ℕ) :
    derivative (OMA.S_mo_220631.legendre (m + 2)) =
      C ((2 * (m + 1) + 1 : ℕ) : ℚ) * OMA.S_mo_220631.legendre (m + 1) +
        derivative (OMA.S_mo_220631.legendre m) := by
  let P : ℚ[X] := X ^ 2 - 1
  have hP : derivative P = 2 * X := by
    simp [P]
    ring
  have h1 : derivative (P ^ (m + 2)) = C (2 * ((m + 2 : ℕ) : ℚ)) * (X * P ^ (m + 1)) := by
    rw [derivative_pow_succ, hP]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_mul, map_add, map_ofNat, map_one]
    ring
  have h2 : derivative (derivative (P ^ (m + 2))) =
      C (2 * ((m + 2 : ℕ) : ℚ)) *
        (C ((2 * (m + 1) + 1 : ℕ) : ℚ) * P ^ (m + 1) +
          C (2 * ((m + 1 : ℕ) : ℚ)) * P ^ m) := by
    rw [h1, derivative_C_mul, derivative_mul, derivative_X, one_mul, derivative_pow_succ, hP]
    rw [show X * (C ((m : ℚ) + 1) * P ^ m * (2 * X)) =
        C (2 * ((m + 1 : ℕ) : ℚ)) * X ^ 2 * P ^ m by
      simp only [Nat.cast_add, Nat.cast_one, map_mul, map_ofNat]
      ring]
    rw [show (X ^ 2 : ℚ[X]) = P + 1 by simp [P]]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      map_add, map_mul, map_ofNat, map_one]
    ring
  have hiter := congrArg (derivative^[m + 1]) h2
  rw [← Function.iterate_succ_apply derivative (m + 1) (derivative (P ^ (m + 2))),
    ← Function.iterate_succ_apply derivative (m + 2) (P ^ (m + 2)),
    iterate_derivative_C_mul, iter_deriv_add, iterate_derivative_C_mul,
    iterate_derivative_C_mul] at hiter
  have hLHS : derivative (OMA.S_mo_220631.legendre (m + 2)) =
      C (1 / ((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ))) *
        derivative (derivative^[m + 2] (P ^ (m + 2))) := by
    unfold OMA.S_mo_220631.legendre
    rw [derivative_C_mul]
  have hRHS1 : C ((2 * (m + 1) + 1 : ℕ) : ℚ) * OMA.S_mo_220631.legendre (m + 1) =
      C ((2 * (m + 1) + 1 : ℕ) : ℚ) *
        (C (1 / ((2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ))) *
          derivative^[m + 1] (P ^ (m + 1))) := by
    unfold OMA.S_mo_220631.legendre
    simp [P]
  have hRHS2 : derivative (OMA.S_mo_220631.legendre m) =
      C (1 / ((2 : ℚ) ^ m * (m.factorial : ℚ))) *
        derivative^[m + 1] (P ^ m) := by
    unfold OMA.S_mo_220631.legendre
    rw [derivative_C_mul, ← Function.iterate_succ_apply' derivative m]
  rw [hLHS, hRHS1, hRHS2, ← Function.iterate_succ_apply' derivative (m + 2) (P ^ (m + 2)), hiter]
  have hm2 : (2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ) ≠ 0 := rat_pow_fac_ne
  have hm1 : (2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) ≠ 0 := rat_pow_fac_ne
  have hm0 : (2 : ℚ) ^ m * (m.factorial : ℚ) ≠ 0 := rat_pow_fac_ne
  have hfac1 : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac2 : ((m + 2).factorial : ℚ) = ((m + 2 : ℕ) : ℚ) * ((m + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hc1 : C (1 / ((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ))) *
      (C (2 * ((m + 2 : ℕ) : ℚ)) * C ((2 * (m + 1) + 1 : ℕ) : ℚ)) =
      C ((2 * (m + 1) + 1 : ℕ) : ℚ) *
        C (1 / ((2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ))) := by
    rw [← C_mul, ← C_mul, ← C_mul]
    congr 1
    apply mul_left_cancel₀ hm2
    apply mul_right_cancel₀ hm1
    simp only [one_div]
    calc ((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ)) *
          (((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ))⁻¹ *
            (2 * ((m + 2 : ℕ) : ℚ) * ((2 * (m + 1) + 1 : ℕ) : ℚ))) *
          ((2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ))
        = (2 * ((m + 2 : ℕ) : ℚ) * ((2 * (m + 1) + 1 : ℕ) : ℚ)) *
            ((2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ)) := by
          rw [mul_inv_cancel_left₀ hm2]
      _ = ((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ)) *
            ((2 * (m + 1) + 1 : ℕ) : ℚ) := by
          rw [hfac2, pow_succ]
          ring
      _ = ((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ)) *
            (((2 * (m + 1) + 1 : ℕ) : ℚ) *
              ((2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ))⁻¹) *
            ((2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ)) := by
          rw [mul_assoc _ _ ((2 : ℚ) ^ (m + 1) * _),
            inv_mul_cancel_right₀ hm1]
  have hc2 : C (1 / ((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ))) *
      (C (2 * ((m + 2 : ℕ) : ℚ)) * C (2 * ((m + 1 : ℕ) : ℚ))) =
      C (1 / ((2 : ℚ) ^ m * (m.factorial : ℚ))) := by
    rw [← C_mul, ← C_mul]
    congr 1
    apply mul_left_cancel₀ hm2
    apply mul_right_cancel₀ hm0
    simp only [one_div]
    calc ((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ)) *
          (((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ))⁻¹ *
            (2 * ((m + 2 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ)))) *
          ((2 : ℚ) ^ m * (m.factorial : ℚ))
        = (2 * ((m + 2 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ))) *
            ((2 : ℚ) ^ m * (m.factorial : ℚ)) := by
          rw [mul_inv_cancel_left₀ hm2]
      _ = (2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ) := by
          rw [hfac2, hfac1, pow_succ, pow_succ]
          ring
      _ = ((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ)) *
            ((2 : ℚ) ^ m * (m.factorial : ℚ))⁻¹ *
            ((2 : ℚ) ^ m * (m.factorial : ℚ)) := by
          rw [inv_mul_cancel_right₀ hm0]
  rw [mul_add (C (2 * ((m + 2 : ℕ) : ℚ))), mul_add (C (1 / ((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ))))]
  refine congrArg₂ (· + ·) ?_ ?_
  · calc _ = (C (1 / ((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ))) *
            (C (2 * ((m + 2 : ℕ) : ℚ)) * C ((2 * (m + 1) + 1 : ℕ) : ℚ))) *
          derivative^[m + 1] (P ^ (m + 1)) := by ring
      _ = _ := by rw [hc1]; ring
  · calc _ = (C (1 / ((2 : ℚ) ^ (m + 2) * ((m + 2).factorial : ℚ))) *
            (C (2 * ((m + 2 : ℕ) : ℚ)) * C (2 * ((m + 1 : ℕ) : ℚ)))) *
          derivative^[m + 1] (P ^ m) := by ring
      _ = _ := by rw [hc2]

private lemma sum_legendre (n : ℕ) :
    ∑ i ∈ Finset.range (n / 2 + 1),
      C ((2 * (n - 2 * i) + 1 : ℕ) : ℚ) * OMA.S_mo_220631.legendre (n - 2 * i) =
      derivative (OMA.S_mo_220631.legendre (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero,
        mul_zero, Nat.cast_one, map_one, one_mul]
      unfold OMA.S_mo_220631.legendre
      rw [derivative_C_mul, ← Function.iterate_succ_apply' derivative 1]
      ext j
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, map_one,
        Function.iterate_zero_apply, pow_one, Nat.factorial_one,
        coeff_C_mul, coeff_iterate_derivative, coeff_sub, coeff_X_pow, coeff_one,
        nsmul_eq_mul]
      rcases j with _ | j <;> simp [Nat.descFactorial]
    | 1 =>
      simp only [show (1 : ℕ) / 2 + 1 = 1 by decide, Finset.range_one, Finset.sum_singleton,
        mul_zero, tsub_zero, show 2 * 1 + 1 = 3 by decide, Nat.cast_ofNat]
      unfold OMA.S_mo_220631.legendre
      have hsq : ((X ^ 2 - 1 : ℚ[X]) ^ 2) = X ^ 4 - C 2 * X ^ 2 + 1 := by
        rw [map_ofNat]
        ring
      rw [hsq, derivative_C_mul, ← Function.iterate_succ_apply' derivative 2]
      ext j
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
        show (1 + 1 : ℕ) = 2 by decide, Nat.factorial_two, Nat.cast_ofNat,
        coeff_C_mul, coeff_iterate_derivative, coeff_add, coeff_sub, coeff_X_pow,
        coeff_one, nsmul_eq_mul]
      rcases j with _ | _ | _ | j
      · simp [Nat.descFactorial]
      · simp [Nat.descFactorial]
        norm_num
      · simp [Nat.descFactorial]
      · simp [Nat.descFactorial]
    | m + 2 =>
      have hdiv : (m + 2) / 2 + 1 = m / 2 + 1 + 1 := by omega
      rw [hdiv, Finset.sum_range_succ']
      simp only [mul_zero, tsub_zero]
      have htail : ∑ i ∈ Finset.range (m / 2 + 1),
          C ((2 * (m + 2 - 2 * (i + 1)) + 1 : ℕ) : ℚ) *
            OMA.S_mo_220631.legendre (m + 2 - 2 * (i + 1)) =
          ∑ i ∈ Finset.range (m / 2 + 1),
            C ((2 * (m - 2 * i) + 1 : ℕ) : ℚ) * OMA.S_mo_220631.legendre (m - 2 * i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : m + 2 - 2 * (i + 1) = m - 2 * i := by omega
        rw [hsub]
      rw [htail, ih m (by omega), add_comm, show m + 2 + 1 = (m + 1) + 2 by omega, legendre_rec (m + 1)]

theorem OMA.solution : type_of% @OMA.S_mo_220631.main := by
  intro n
  unfold OMA.S_mo_220631.minimizer
  rw [sum_legendre n]
  have hder : derivative (OMA.S_mo_220631.legendre (n + 1)) =
      C (1 / ((2 : ℚ) ^ (n + 1) * ((n + 1).factorial : ℚ))) *
        derivative^[n + 2] ((X ^ 2 - 1) ^ (n + 1)) := by
    unfold OMA.S_mo_220631.legendre
    rw [derivative_C_mul, ← Function.iterate_succ_apply' derivative (n + 1)]
  rw [hder]
  have hpow : ((X ^ 2 - 1 : ℚ[X]) ^ (n + 1)) =
      ∑ k ∈ Finset.range (n + 2),
        C ((-1 : ℚ) ^ (n + 1 - k) * ((n + 1).choose k : ℚ)) * X ^ (2 * k) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hm1 : (-1 : ℚ[X]) = C (-1 : ℚ) := by simp
    rw [hm1, ← C_pow, ← pow_mul, ← C_eq_natCast, mul_assoc, ← C_mul,
      mul_comm (X ^ (2 * k))]
  rw [hpow, iterate_derivative_sum]
  ext j
  simp only [coeff_C_mul, finsetSum_coeff, iterate_derivative_C_mul, coeff_iterate_derivative,
    coeff_X_pow, nsmul_eq_mul, mul_ite, mul_zero, mul_one]
  by_cases hmem : j ≤ n ∧ Even (n - j)
  · obtain ⟨t, ht⟩ := hmem.2
    have ht_le : t ≤ n / 2 := by omega
    have ht_mem : t ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
    let k := n + 1 - t
    have hk_mem : k ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
    have hLHS : (∑ x ∈ Finset.range (n + 2),
        if j + (n + 2) = 2 * x then
          (-1 : ℚ) ^ (n + 1 - x) * ((n + 1).choose x : ℚ) *
            ((j + (n + 2)).descFactorial (n + 2) : ℚ)
        else 0) =
        (-1 : ℚ) ^ (n + 1 - k) * ((n + 1).choose k : ℚ) *
          ((j + (n + 2)).descFactorial (n + 2) : ℚ) := by
      have hcongr : ∑ x ∈ Finset.range (n + 2),
          (if j + (n + 2) = 2 * x then
            (-1 : ℚ) ^ (n + 1 - x) * ((n + 1).choose x : ℚ) *
              ((j + (n + 2)).descFactorial (n + 2) : ℚ)
          else 0) =
          ∑ x ∈ Finset.range (n + 2),
          (if x = k then
            (-1 : ℚ) ^ (n + 1 - x) * ((n + 1).choose x : ℚ) *
              ((j + (n + 2)).descFactorial (n + 2) : ℚ)
          else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : j + (n + 2) = 2 * x ↔ x = k := by omega
        simp [hiff]
      rw [hcongr, Finset.sum_ite_eq']
      simp [hk_mem]
    have hRHS : (∑ x ∈ Finset.range (n / 2 + 1),
        if j = n - 2 * x then
          (-1 : ℚ) ^ x * OMA.S_mo_220631.borel (n - x) x / (2 : ℚ) ^ n
        else 0) =
        (-1 : ℚ) ^ t * OMA.S_mo_220631.borel (n - t) t / (2 : ℚ) ^ n := by
      have hcongr : ∑ x ∈ Finset.range (n / 2 + 1),
          (if j = n - 2 * x then
            (-1 : ℚ) ^ x * OMA.S_mo_220631.borel (n - x) x / (2 : ℚ) ^ n
          else 0) =
          ∑ x ∈ Finset.range (n / 2 + 1),
          (if x = t then
            (-1 : ℚ) ^ x * OMA.S_mo_220631.borel (n - x) x / (2 : ℚ) ^ n
          else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxlt := Finset.mem_range.mp hx
        have hiff : j = n - 2 * x ↔ x = t := by omega
        simp [hiff]
      rw [hcongr, Finset.sum_ite_eq']
      simp [ht_mem]
    rw [hLHS, hRHS]
    unfold OMA.S_mo_220631.borel
    have hjk : j + (n + 2) = 2 * k := by omega
    rw [hjk, Nat.descFactorial_eq_factorial_mul_choose]
    have hsym1 : (2 * (n - t) + 2).choose (n - t - t) = (2 * k).choose (n + 2) := by
      have h1 : 2 * (n - t) + 2 = 2 * k := by omega
      have h2 : 2 * k - (n - t - t) = n + 2 := by omega
      rw [h1, ← Nat.choose_symm (by omega : n - t - t ≤ 2 * k), h2]
    have hchoose_rel : (n - t + 1) * (n + 1).choose k = (n + 1) * n.choose t := by
      have hsub1 : (n + 1).choose k = (n + 1).choose t := by
        dsimp only [k]
        exact Nat.choose_symm (by omega : t ≤ n + 1)
      have hsub2 : n.choose t = n.choose (n - t) :=
        (Nat.choose_symm (by omega : t ≤ n)).symm
      rw [hsub1, hsub2]
      have hmc := Nat.add_one_mul_choose_eq n (n - t)
      have hsym3 : (n + 1).choose (n - t + 1) = (n + 1).choose t := by
        rw [← Nat.choose_symm (by omega : t ≤ n + 1)]
        congr 1
        omega
      rw [hsym3] at hmc
      linarith
    have hpow_neg : n + 1 - k = t := by omega
    rw [hsym1, hpow_neg]
    have hcast : ((n - t + 1 : ℕ) : ℚ) * ((n + 1).choose k : ℚ) =
        ((n + 1 : ℕ) : ℚ) * (n.choose t : ℚ) := by exact_mod_cast hchoose_rel
    have hfac2 : ((n + 2).factorial : ℚ) = ((n + 2 : ℕ) : ℚ) * ((n + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hsub_cast : ((n - t + 1 : ℕ) : ℚ) = (n : ℚ) - (t : ℚ) + 1 := by
      have ht_le_n : t ≤ n := by omega
      rw [Nat.cast_add, Nat.cast_sub ht_le_n, Nat.cast_one]
    have hcast_n1 : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by norm_cast
    have hcast_n2 : ((n + 2 : ℕ) : ℚ) = (n : ℚ) + 2 := by norm_cast
    rw [hsub_cast, hcast_n1] at hcast
    have hntt : n - t + t = n := by omega
    have hcast_nt : ((n - t : ℕ) : ℚ) + 1 = (n : ℚ) - (t : ℚ) + 1 := by
      have ht_le_n : t ≤ n := by omega
      rw [Nat.cast_sub ht_le_n]
    have hn1_ne : (n : ℚ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hn2_ne : (n : ℚ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
    have hnt_ne : (n : ℚ) - (t : ℚ) + 1 ≠ 0 := by
      rw [← hsub_cast]
      exact_mod_cast (Nat.succ_ne_zero (n - t))
    have hfac1_ne : ((n + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    have h2n_ne : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have hdiv1 : ((n + 1).choose k : ℚ) / ((n : ℚ) + 1) =
        (n.choose t : ℚ) / ((n : ℚ) - (t : ℚ) + 1) := by
      rw [div_eq_div_iff hn1_ne hnt_ne]
      linarith [hcast]
    have hkill : (2 : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 2)) *
        (1 / ((2 : ℚ) ^ (n + 1) * ((n + 1).factorial : ℚ)) *
          ((-1 : ℚ) ^ t * ((n + 1).choose k : ℚ) *
            (((n : ℚ) + 2) * ((n + 1).factorial : ℚ) * ((2 * k).choose (n + 2) : ℚ)))) =
        (-1 : ℚ) ^ t * ((2 * k).choose (n + 2) : ℚ) *
          (((n + 1).choose k : ℚ) / ((n : ℚ) + 1)) / (2 : ℚ) ^ n := by
      have hden_ne : (2 : ℚ) ^ n * 2 * ((n : ℚ) + 1) * ((n : ℚ) + 2) *
          ((n + 1).factorial : ℚ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2n_ne two_ne_zero) hn1_ne) hn2_ne)
          hfac1_ne
      apply mul_right_cancel₀ hden_ne
      rw [pow_succ]
      have ha : (((n : ℚ) + 1) * ((n : ℚ) + 2)) ≠ 0 := mul_ne_zero hn1_ne hn2_ne
      have hb : ((2 : ℚ) ^ n * 2 * ((n + 1).factorial : ℚ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero h2n_ne two_ne_zero) hfac1_ne
      calc (2 : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 2)) *
            (1 / ((2 : ℚ) ^ n * 2 * ((n + 1).factorial : ℚ)) *
              ((-1 : ℚ) ^ t * ((n + 1).choose k : ℚ) *
                (((n : ℚ) + 2) * ((n + 1).factorial : ℚ) * ((2 * k).choose (n + 2) : ℚ)))) *
            ((2 : ℚ) ^ n * 2 * ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n + 1).factorial : ℚ))
          = (2 : ℚ) * (((((n : ℚ) + 1) * ((n : ℚ) + 2))⁻¹ * (((n : ℚ) + 1) * ((n : ℚ) + 2)))) *
              (((2 : ℚ) ^ n * 2 * ((n + 1).factorial : ℚ))⁻¹ *
                ((2 : ℚ) ^ n * 2 * ((n + 1).factorial : ℚ))) *
              ((-1 : ℚ) ^ t * ((n + 1).choose k : ℚ) *
                (((n : ℚ) + 2) * ((n + 1).factorial : ℚ) * ((2 * k).choose (n + 2) : ℚ))) := by
            simp only [div_eq_mul_inv]
            ring
        _ = 2 * (-1 : ℚ) ^ t * ((n + 1).choose k : ℚ) *
              (((n : ℚ) + 2) * ((n + 1).factorial : ℚ) * ((2 * k).choose (n + 2) : ℚ)) := by
            rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ hb]
            ring
        _ = (-1 : ℚ) ^ t * ((2 * k).choose (n + 2) : ℚ) * ((n + 1).choose k : ℚ) *
              ((((n : ℚ) + 1)⁻¹ * ((n : ℚ) + 1))) * (((2 : ℚ) ^ n)⁻¹ * (2 : ℚ) ^ n) *
              (2 * ((n : ℚ) + 2) * ((n + 1).factorial : ℚ)) := by
            rw [inv_mul_cancel₀ hn1_ne, inv_mul_cancel₀ h2n_ne]
            ring
        _ = (-1 : ℚ) ^ t * ((2 * k).choose (n + 2) : ℚ) *
              (((n + 1).choose k : ℚ) / ((n : ℚ) + 1)) / (2 : ℚ) ^ n *
              ((2 : ℚ) ^ n * 2 * ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n + 1).factorial : ℚ)) := by
            simp only [div_eq_mul_inv]
            ring
    rw [Nat.cast_mul, hfac2, hcast_n2]
    calc (2 : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 2)) *
          (1 / ((2 : ℚ) ^ (n + 1) * ((n + 1).factorial : ℚ)) *
            ((-1 : ℚ) ^ t * ((n + 1).choose k : ℚ) *
              (((n : ℚ) + 2) * ((n + 1).factorial : ℚ) * ((2 * k).choose (n + 2) : ℚ))))
        = (-1 : ℚ) ^ t * ((2 * k).choose (n + 2) : ℚ) *
            (((n + 1).choose k : ℚ) / ((n : ℚ) + 1)) / (2 : ℚ) ^ n := hkill
      _ = (-1 : ℚ) ^ t * (((2 * k).choose (n + 2) : ℚ) * (n.choose t : ℚ) /
            ((n : ℚ) - (t : ℚ) + 1)) / (2 : ℚ) ^ n := by
          rw [hdiv1]
          ring
      _ = (-1 : ℚ) ^ t * (((2 * k).choose (n + 2) : ℚ) * ((n - t + t).choose t : ℚ) /
            ((n - t : ℕ) + 1 : ℚ)) / (2 : ℚ) ^ n := by
          rw [hntt, hcast_nt]
  · have hsum1 : (∑ x ∈ Finset.range (n + 2),
        if j + (n + 2) = 2 * x then
          (-1 : ℚ) ^ (n + 1 - x) * ((n + 1).choose x : ℚ) *
            ((j + (n + 2)).descFactorial (n + 2) : ℚ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxlt := Finset.mem_range.mp hx
      rw [if_neg]
      intro heq
      apply hmem
      refine ⟨by omega, ⟨n + 1 - x, by omega⟩⟩
    have hsum2 : (∑ x ∈ Finset.range (n / 2 + 1),
        if j = n - 2 * x then
          (-1 : ℚ) ^ x * OMA.S_mo_220631.borel (n - x) x / (2 : ℚ) ^ n
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxlt := Finset.mem_range.mp hx
      rw [if_neg]
      intro heq
      apply hmem
      refine ⟨by omega, ⟨x, by omega⟩⟩
    rw [hsum1, hsum2]
    simp
