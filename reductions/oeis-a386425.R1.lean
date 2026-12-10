import OMAStatements.S_oeis_a386425

-- Reduction oeis-a386425.R1 of A386425: Odd composites k such that sigma(k) has the same powerful part as k, where sigma is the sum of divisors function.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a386425_R1

/-!
For an odd square `k > 1` the powerful part of `k` is `k` itself. So `pp(σ k) = pp k` forces
`σ k = r * k` with `r` odd, coprime to `k` and `r ≥ 3`. The case `r = 3` (then `3 ∤ k`) and the
case `r ≥ 5` are the two remaining statements about odd multiperfect squares.
-/

/-- No odd square `k > 1` coprime to `3` is triperfect. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 1 < k → IsSquare k → ¬ 3 ∣ k → ArithmeticFunction.sigma 1 k ≠ 3 * k

/-- No odd square `k > 1` has `σ k = r * k` with `r ≥ 5` odd and coprime to `k`. -/
def H2 : Prop :=
  ∀ k r : ℕ, Odd k → 1 < k → IsSquare k → Odd r → 5 ≤ r → Nat.Coprime r k →
    ArithmeticFunction.sigma 1 k ≠ r * k

lemma sigma_pow_odd (p e : ℕ) (hp : p.Prime) (h : p = 2 ∨ Even e) :
    Odd (ArithmeticFunction.sigma 1 (p ^ e)) := by
  rcases hp.eq_two_or_odd' with rfl | hpo
  · rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, Finset.sum_range_succ',
      pow_zero]
    refine ⟨∑ i ∈ Finset.range e, 2 ^ i, ?_⟩
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · have he : Even e := by
      rcases h with h | h
      · subst h; exact absurd hpo (by decide)
      · exact h
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.odd_iff, Finset.sum_nat_mod]
    have hone : ∀ i ∈ Finset.range (e + 1), p ^ i % 2 = 1 := fun i _ => by
      rw [Nat.pow_mod, Nat.odd_iff.1 hpo, one_pow]; norm_num
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    obtain ⟨r, hr⟩ := he
    omega

lemma sigma_odd (n : ℕ) (hn : n ≠ 0) (h : ∀ p, p.Prime → p ≠ 2 → Even (n.factorization p)) :
    Odd (ArithmeticFunction.sigma 1 n) := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization (ArithmeticFunction.sigma 1)
    ArithmeticFunction.isMultiplicative_sigma hn, Nat.odd_iff, Finsupp.prod, Finset.prod_nat_mod]
  have hone : ∀ p ∈ n.factorization.support,
      ArithmeticFunction.sigma 1 (p ^ n.factorization p) % 2 = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hp)
    apply Nat.odd_iff.1
    apply sigma_pow_odd p _ hpp
    by_cases h2 : p = 2
    · exact Or.inl h2
    · exact Or.inr (h p hpp h2)
  rw [Finset.prod_congr rfl hone, Finset.prod_const_one]; norm_num

/-- The exponent of `p` in the powerful part. -/
lemma pp_factorization {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    (OMA.S_oeis_a386425.powerfulPart n).factorization p =
      if 2 ≤ n.factorization p then n.factorization p else 0 := by
  unfold OMA.S_oeis_a386425.powerfulPart
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).ne_zero)]
  rw [Finset.sum_apply']
  have hterm : ∀ q ∈ n.primeFactors.filter (fun q => 2 ≤ n.factorization q),
      (q ^ n.factorization q).factorization p = if q = p then n.factorization p else 0 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1
    rw [hqp.factorization_pow, Finsupp.single_apply]
    split_ifs with h <;> simp_all
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases h2 : 2 ≤ n.factorization p
  · have hpmem : p ∈ n.primeFactors.filter (fun q => 2 ≤ n.factorization q) := by
      refine Finset.mem_filter.2 ⟨?_, h2⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    simp [hpmem, h2]
  · have hpmem : p ∉ n.primeFactors.filter (fun q => 2 ≤ n.factorization q) := by
      intro h
      exact h2 (Finset.mem_filter.1 h).2
    simp [hpmem, h2]

lemma pp_ne_zero (n : ℕ) : OMA.S_oeis_a386425.powerfulPart n ≠ 0 := by
  unfold OMA.S_oeis_a386425.powerfulPart
  rw [Finset.prod_ne_zero_iff]
  intro q hq
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).ne_zero

lemma pp_dvd {n : ℕ} (hn : n ≠ 0) : OMA.S_oeis_a386425.powerfulPart n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (pp_ne_zero n) hn]
  intro p
  rw [pp_factorization hn]
  split_ifs <;> omega

lemma one_lt_sigma_div {k : ℕ} (hk : 1 < k) : k < ArithmeticFunction.sigma 1 k := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h1 : 1 ∈ k.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hk
  have := Finset.single_le_sum (f := fun d => d) (fun d _ => Nat.zero_le d) h1
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386425.main := by
  rintro h1 h2 k ⟨hodd, hk1, -, hpp⟩ hsq
  obtain ⟨m, rfl⟩ := hsq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hk1
  have hk0 : m * m ≠ 0 := by positivity
  set s := ArithmeticFunction.sigma 1 (m * m) with hs
  have hfk : ∀ p, Even ((m * m).factorization p) := by
    intro p
    rw [Nat.factorization_mul hm0 hm0, Finsupp.add_apply]
    exact ⟨_, rfl⟩
  have hs_odd : Odd s := sigma_odd _ hk0 (fun p _ _ => hfk p)
  have hs0 : s ≠ 0 := by obtain ⟨t, ht⟩ := hs_odd; omega
  -- the powerful part of the square is the square itself
  have hppk : OMA.S_oeis_a386425.powerfulPart (m * m) = m * m := by
    apply Nat.eq_of_factorization_eq (pp_ne_zero _) hk0
    intro p
    rw [pp_factorization hk0]
    obtain ⟨t, ht⟩ := hfk p
    split_ifs <;> omega
  rw [hppk] at hpp
  -- exponent comparison
  have hexp : ∀ p, (m * m).factorization p = if 2 ≤ s.factorization p then s.factorization p else 0 := by
    intro p
    rw [← pp_factorization hs0, hpp]
  obtain ⟨r, hr⟩ : m * m ∣ s := hpp ▸ pp_dvd hs0
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hs0 hr
  have hsr : ∀ p, s.factorization p = (m * m).factorization p + r.factorization p := by
    intro p
    rw [hr, Nat.factorization_mul hk0 hr0, Finsupp.add_apply]
  have hcop : Nat.Coprime r (m * m) := by
    apply Nat.coprime_of_dvd
    intro p hp hpr hpk
    have hvr : 1 ≤ r.factorization p :=
      (hp.dvd_iff_one_le_factorization hr0).1 hpr
    have hvk : 1 ≤ (m * m).factorization p :=
      (hp.dvd_iff_one_le_factorization hk0).1 hpk
    have h1 := hexp p
    have h2 := hsr p
    obtain ⟨t, ht⟩ := hfk p
    split_ifs at h1 <;> omega
  have hr_odd : Odd r := by
    rw [hr] at hs_odd
    exact (Nat.odd_mul.1 hs_odd).2
  have hlt := one_lt_sigma_div hk1
  rw [← hs, hr] at hlt
  have hr2 : 2 ≤ r := by
    by_contra h
    have hr1 : r = 1 := by omega
    rw [hr1, mul_one] at hlt
    exact lt_irrefl _ hlt
  rcases Nat.lt_or_ge r 5 with hr5 | hr5
  · have hr3 : r = 3 := by
      obtain ⟨t, ht⟩ := hr_odd
      omega
    subst hr3
    apply h1 (m * m) hodd hk1 ⟨m, rfl⟩
    · intro h3
      exact Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.1 hcop h3
    · rw [← hs, hr, mul_comm]
  · apply h2 (m * m) r hodd hk1 ⟨m, rfl⟩ hr_odd hr5 hcop
    rw [← hs, hr, mul_comm]

end OMA.R_oeis_a386425_R1
