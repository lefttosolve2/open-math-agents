import OMAReductions.R_oeis_a191363_R1_H2_R1_H2_R1

-- Step oeis-a191363.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a191363.R1.H2.R1.H2.R1
-- Credit: @josusanmartin
-- Since p is coprime to w, sigma(u) = sigma(p^e) sigma(w^2) with sigma(p^e) = 1 mod p, while u is 0 mod p, so sigma(u) = u + b would force sigma(w^2) = b mod p.

lemma oma_sig_pp (p v : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 (p ^ v) % p = 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  have hd : p ∣ ∑ i ∈ Finset.range v, p ^ (i + 1) :=
    Finset.dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
  obtain ⟨c, hc⟩ := hd
  rw [hc, pow_zero, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hp.one_lt

theorem OMA.solution : OMA.R_oeis_a191363_R1_H2_R1_H2_R1.H1 := by
  intro a u b p e w ha hu huo hb hnpp hbig hub hp hp4 he4 he5 hpw hu2 hne heq
  apply hne
  have hc : Nat.Coprime (p ^ e) (w ^ 2) := Nat.Coprime.pow e 2 hpw
  have hm : ArithmeticFunction.sigma 1 u = ArithmeticFunction.sigma 1 (p ^ e) *
      ArithmeticFunction.sigma 1 (w ^ 2) := by
    rw [hu2]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc
  have hpu : p ∣ u := by
    rw [hu2]
    exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
  have h1 : ArithmeticFunction.sigma 1 u % p = ArithmeticFunction.sigma 1 (w ^ 2) % p := by
    rw [hm, Nat.mul_mod, oma_sig_pp p e hp, one_mul, Nat.mod_mod]
  have h2 : (u + b) % p = b % p := by
    obtain ⟨c, hc⟩ := hpu
    rw [hc, Nat.mul_add_mod]
  rw [← h1, heq, h2]
