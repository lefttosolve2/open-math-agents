import OMAReductions.R_OeisA17666_conjecture_R1_H1_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem par_sol (r : ℕ) (hr : r ≠ 0) (ho : Odd r) (hs : σ 1 r % 2 = 1) : ∃ m, r = m ^ 2 := by
  have h1 : σ 1 r % 2 = r.divisors.card % 2 := by
    rw [sigma_one_apply, Finset.sum_nat_mod, Finset.card_eq_sum_ones]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    exact Nat.odd_iff.1 (ho.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
  have h2 : ∀ p ∈ r.primeFactors, 2 ∣ r.factorization p := by
    intro p hp
    by_contra hc
    have h3 : 2 ∣ r.divisors.card := by
      rw [Nat.card_divisors hr]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hp)
      omega
    omega
  refine ⟨∏ p ∈ r.primeFactors, p ^ (r.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hr]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul, Nat.div_mul_cancel (h2 p hp)]

theorem s1_sol (p : ℕ) (hp : p % 4 = 1) (k : ℕ) : (∑ i ∈ Finset.range k, p ^ i) % 4 = k % 4 := by
  have h : ∀ i, p ^ i % 4 = 1 := by
    intro i
    rw [Nat.pow_mod, hp, one_pow]
    try norm_num
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, h]
    omega

theorem s3_sol (p : ℕ) (hp : p % 4 = 3) (k : ℕ) : (∑ i ∈ Finset.range (2 * k), p ^ i) % 4 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : p ^ (2 * k) % 4 = 1 := by
      rw [pow_mul, Nat.pow_mod, Nat.pow_mod p, hp]
      norm_num
    have h' : p ^ (2 * k + 1) % 4 = 3 := by
      rw [pow_succ, Nat.mul_mod, h, hp]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    omega

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H1_R2.H1 := by
  intro n ho hs
  have hn : n ≠ 0 := by
    rintro rfl
    simp at ho
  have hex : ∃ p ∈ n.primeFactors, ¬ 2 ∣ n.factorization p := by
    by_contra hc
    have h3 : n.divisors.card % 2 = 1 := by
      rw [Nat.card_divisors hn, ← Nat.odd_iff]
      refine Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun p hp => ?_
      have : 2 ∣ n.factorization p := by
        by_contra h
        exact hc ⟨p, hp, h⟩
      rw [Nat.odd_iff]
      omega
    have h1 : σ 1 n % 2 = n.divisors.card % 2 := by
      rw [sigma_one_apply, Finset.sum_nat_mod, Finset.card_eq_sum_ones]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      exact Nat.odd_iff.1 (ho.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
    omega
  obtain ⟨p, hpm, hpe⟩ := hex
  have hp := Nat.prime_of_mem_primeFactors hpm
  set e := n.factorization p with he
  set r := n / p ^ e with hr
  have hnr : p ^ e * r = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hnr
    exact hn hnr.symm
  have hcop : Nat.Coprime p r := Nat.coprime_ordCompl hp hn
  have hmul : σ 1 n = σ 1 (p ^ e) * σ 1 r := by
    conv_lhs => rw [← hnr]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left e)
  have hro : Odd r := ho.of_dvd_nat (hnr ▸ Dvd.intro_left _ rfl)
  have hpo : Odd p := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpm)
  rw [Nat.odd_iff] at hpo
  have hsum : σ 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
    rw [sigma_one_apply, Nat.sum_divisors_prime_pow hp]
  have hev : σ 1 (p ^ e) % 2 = 0 := by
    rw [hsum, Finset.sum_nat_mod]
    have : ∀ i ∈ Finset.range (e + 1), p ^ i % 2 = 1 := by
      intro i _
      rw [Nat.pow_mod, hpo, one_pow]
      try norm_num
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  rw [hmul] at hs
  have hsr : σ 1 r % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (σ 1 r) with h | h
    · have : 4 ∣ σ 1 (p ^ e) * σ 1 r :=
        mul_dvd_mul (Nat.dvd_of_mod_eq_zero hev) (Nat.dvd_of_mod_eq_zero h)
      omega
    · exact h
  have hp1 : p % 4 = 1 := by
    by_contra h
    have h3 : p % 4 = 3 := by omega
    have := s3_sol p h3 ((e + 1) / 2)
    rw [show 2 * ((e + 1) / 2) = e + 1 by omega, ← hsum] at this
    have : 4 ∣ σ 1 (p ^ e) * σ 1 r := (Nat.dvd_of_mod_eq_zero this).mul_right _
    omega
  have he4 : e % 4 = 1 := by
    have h1 := s1_sol p hp1 (e + 1)
    rw [← hsum] at h1
    rw [Nat.mul_mod, h1] at hs
    have h2 : (e + 1) % 4 = 0 ∨ (e + 1) % 4 = 2 := by omega
    rcases h2 with h2 | h2
    · rw [h2] at hs
      simp at hs
    · omega
  obtain ⟨m, hm⟩ := par_sol r hr0 hro hsr
  refine ⟨p, e, m, hp, hp1, he4, ?_, ?_⟩
  · intro h
    have : p ∣ r := hm ▸ dvd_pow h two_ne_zero
    exact (hp.coprime_iff_not_dvd.1 hcop) this
  · rw [← hm, hnr]
