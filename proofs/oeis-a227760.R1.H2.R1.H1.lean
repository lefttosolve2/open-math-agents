import OMAReductions.R_oeis_a227760_R1_H2_R1

-- Step oeis-a227760.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a227760.R1.H2.R1

/-! Write sigma(n) = p^e m with p, m coprime; sigma(sigma n) = sigma(p^e) sigma(m) = sigma(m) mod p since sigma(p^e) = 1 mod p, while sigma(n) + n = n mod p. -/

theorem OMA.solution : OMA.R_oeis_a227760_R1_H2_R1.H1 := by
  intro n p hn _ hp hpd hne heq
  have hN : ArithmeticFunction.sigma 1 n ≠ 0 :=
    (ArithmeticFunction.sigma_pos 1 n (Nat.pos_iff_ne_zero.mp hn)).ne'
  set N := ArithmeticFunction.sigma 1 n with hNdef
  set e := N.factorization p
  set m := N / p ^ e
  have hsplit : p ^ e * m = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hcop : Nat.Coprime (p ^ e) m := (Nat.coprime_ordCompl hp hN).pow_left e
  have hmul : ArithmeticFunction.sigma 1 N =
      ArithmeticFunction.sigma 1 (p ^ e) * ArithmeticFunction.sigma 1 m := by
    conv_lhs => rw [← hsplit]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hA : ArithmeticFunction.sigma 1 (p ^ e) % p = 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    have hd : p ∣ ∑ i ∈ Finset.range e, p ^ (i + 1) :=
      Finset.dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
    obtain ⟨k, hk⟩ := hd
    rw [hk, pow_zero, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hp.one_lt
  have h1 : ArithmeticFunction.sigma 1 N % p = ArithmeticFunction.sigma 1 m % p := by
    rw [hmul, Nat.mul_mod, hA, one_mul, Nat.mod_mod]
  have h2 : (N + n) % p = n % p := by
    obtain ⟨k, hk⟩ := hpd
    rw [hk, Nat.mul_add_mod]
  apply hne
  rw [← h1, heq, h2]
