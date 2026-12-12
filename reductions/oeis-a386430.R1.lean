import OMAStatements.S_oeis_a386430

namespace OMA.R_oeis_a386430_R1

open OMA.S_oeis_a386430 ArithmeticFunction

private theorem nextPrime_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (p + 1)
  exact csInf_mem (show {r : ℕ | p < r ∧ r.Prime}.Nonempty from ⟨q, hq, hprime⟩)

private theorem successor_support {k q : ℕ} (hq : q.Prime) :
    q ∣ A003961 k ↔ ∃ p ∈ k.primeFactors, nextPrime p = q := by
  unfold A003961 Finsupp.prod
  rw [Nat.support_factorization, hq.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨p, hp, hd⟩
    exact ⟨p, hp, ((Nat.prime_dvd_prime_iff_eq hq (nextPrime_spec p).2).mp
      (hq.dvd_of_dvd_pow hd)).symm⟩
  · rintro ⟨p, hp, rfl⟩
    have he := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨p, hp, dvd_pow_self _ he.ne'⟩

private theorem two_not_dvd_successor_product (k : ℕ) : ¬ 2 ∣ A003961 k := by
  intro h
  obtain ⟨p, hp, he⟩ := (successor_support Nat.prime_two).mp h
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hn := (nextPrime_spec p).1
  omega

private theorem member_sigma_not_dvd_two {k : ℕ} (hk : InA386430 k) : ¬ 2 ∣ sigma 1 k := by
  intro hd
  have hk0 : k ≠ 0 := by rintro rfl; simpa using hk.1
  have hk2 : ¬ 2 ∣ k := fun h => (Nat.not_even_iff_odd.mpr hk.1) (even_iff_two_dvd.mpr h)
  have he := hk.2 2 Nat.prime_two hd (two_not_dvd_successor_product k)
  rw [Nat.factorization_eq_zero_of_not_dvd hk2] at he
  exact (Nat.prime_two.factorization_pos_of_dvd (sigma_pos 1 k hk0).ne' hd).ne' he.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b686d6f0e663e11fc8c9c64d31c5f5627173dce3/reductions/oeis-a228947.R1.lean#L61-L82 (via LTS Wiki)
lemma sigma_even_of_odd_nonsq {n : ℕ} (hn : Odd n) (hsq : ∀ m, m * m ≠ n) :
    Even (sigma 1 n) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) ⟨0, rfl⟩
  rw [sigma_one_apply, ← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := Nat.mem_divisors.mp hd
    have hodd_d : Odd d := Odd.of_dvd_nat hn hd'.1
    have hodd_q : Odd (n / d) := Odd.of_dvd_nat hn (Nat.div_dvd_of_dvd hd'.1)
    rw [(ZMod.natCast_eq_one_iff_odd).mpr hodd_d, (ZMod.natCast_eq_one_iff_odd).mpr hodd_q]
    decide
  · intro d hd _ heq
    have hd' := Nat.mem_divisors.mp hd
    apply hsq d
    calc d * d = d * (n / d) := by rw [heq]
      _ = n := Nat.mul_div_cancel' hd'.1
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn0⟩
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn0

private theorem member_odd_square {k : ℕ} (hk : InA386430 k) :
    ∃ m : ℕ, Odd m ∧ m ^ 2 = k := by
  have h : ∃ m : ℕ, m * m = k := by
    by_contra! hn
    exact member_sigma_not_dvd_two hk (even_iff_two_dvd.mp (sigma_even_of_odd_nonsq hk.1 hn))
  obtain ⟨m, hm⟩ := h
  exact ⟨m, Odd.of_dvd_nat hk.1 ⟨m, hm.symm⟩, by simpa [pow_two] using hm⟩

private theorem successor_support_prime_pow {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n ≠ 0) : q ∣ A003961 (p ^ n) ↔ nextPrime p = q := by
  rw [successor_support hq, Nat.primeFactors_pow _ hn, hp.primeFactors]
  simp

private theorem sigma_prime_pow_not_dvd_self {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ p ∣ sigma 1 (p ^ n) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ' (fun i : ℕ => p ^ i) n, pow_zero]
  have hdiv : p ∣ ∑ i ∈ Finset.range n, p ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self p (Nat.succ_ne_zero i)
  exact fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right hdiv).mpr h)

private theorem square_factorization (m q : ℕ) :
    (m ^ 2).factorization q = 2 * m.factorization q := by
  simp [Nat.factorization_pow, Finsupp.smul_apply]

private theorem nontrivial_member_impossible (h : type_of% @OMA.S_oeis_a386430.main)
    {k : ℕ} (hk : k ≠ 1) : ¬ InA386430 k := by
  intro hmem
  have hodd := member_sigma_not_dvd_two hmem
  have hnotperfect : sigma 1 k ≠ 2 * k := fun eq => hodd ⟨k, eq⟩
  exact hodd (dvd_trans (by decide : 2 ∣ 4) (h k hmem hk hnotperfect))

/-- A repunit of odd length in an odd prime base has a prime divisor other than the next prime. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p ≠ 2 → 0 < a →
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range (2 * a + 1), p ^ i) ∧ nextPrime p ≠ q

/-- A square with several prime factors has a divisor-sum valuation mismatch outside the successor support. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 2 ≤ m.primeFactors.card →
    ∃ q ∈ (sigma 1 (m ^ 2)).primeFactors,
      (∀ p ∈ m.primeFactors, nextPrime p ≠ q) ∧
      2 * m.factorization q ≠ (sigma 1 (m ^ 2)).factorization q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386430.main := by
  intro h1 h2 k hk hk1 _
  exfalso
  obtain ⟨m, hm, rfl⟩ := member_odd_square hk
  by_cases hcard : m.primeFactors.card = 1
  · obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff m).mp
      (isPrimePow_iff_card_primeFactors_eq_one.mpr hcard)
    have hpodd := Odd.of_dvd_nat hm (dvd_pow_self p ha.ne')
    have hp2 : p ≠ 2 := by rintro rfl; norm_num at hpodd
    obtain ⟨q, hq, hdiv, hnext⟩ := h1 p a hp hp2 ha
    rw [← pow_mul, Nat.mul_comm a 2] at hk
    rw [← sigma_one_apply_prime_pow hp] at hdiv
    have hqnp : q ≠ p := by
      rintro rfl
      exact sigma_prime_pow_not_dvd_self hp (2 * a) hdiv
    have hqnot : ¬ q ∣ p ^ (2 * a) := fun h =>
      hqnp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
    have hqnotnext := (successor_support_prime_pow hp hq (by omega : 2 * a ≠ 0)).not.mpr hnext
    have he := hk.2 q hq hdiv hqnotnext
    rw [Nat.factorization_eq_zero_of_not_dvd hqnot] at he
    exact (hq.factorization_pos_of_dvd (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne' hdiv).ne' he.symm
  · have hcard0 : m.primeFactors.card ≠ 0 := by
      intro hz
      rcases Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hz) with hm0 | hm1
      · subst m
        norm_num at hm
      · exact hk1 (by simp [hm1])
    obtain ⟨q, hq, hnext, hdiff⟩ := h2 m hm (by omega)
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hqnot : ¬ q ∣ A003961 (m ^ 2) := by
      intro hd
      obtain ⟨p, hp, he⟩ := (successor_support hprime).mp hd
      rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0)] at hp
      exact hnext p hp he
    exact hdiff (square_factorization m q ▸ hk.2 q hprime (Nat.dvd_of_mem_primeFactors hq) hqnot)

theorem converse : (type_of% @OMA.S_oeis_a386430.main) → H1 ∧ H2 := by
  intro h
  constructor
  · intro p a hp hp2 ha
    by_contra hn
    have hne : p ^ (2 * a) ≠ 1 := (one_lt_pow₀ hp.one_lt (by omega : 2 * a ≠ 0)).ne'
    apply nontrivial_member_impossible h hne
    refine ⟨(hp.odd_of_ne_two hp2).pow, fun q hq hd hnot => ?_⟩
    exfalso
    apply hn
    exact ⟨q, hq, by rwa [← sigma_one_apply_prime_pow hp],
      fun he => hnot ((successor_support_prime_pow hp hq (by omega : 2 * a ≠ 0)).mpr he)⟩
  · intro m hm hcard
    by_contra hn
    have hm1 : m ≠ 1 := by rintro rfl; simp at hcard
    have hm0 : m ≠ 0 := by rintro rfl; simp at hcard
    have hne : m ^ 2 ≠ 1 := (one_lt_pow₀ (by omega : 1 < m) (by decide : 2 ≠ 0)).ne'
    apply nontrivial_member_impossible h hne
    refine ⟨hm.pow, fun q hq hd hnot => ?_⟩
    rw [square_factorization]
    by_contra hdiff
    apply hn
    refine ⟨q, hq.mem_primeFactors hd (sigma_pos 1 _ (pow_ne_zero _ hm0)).ne', ?_, hdiff⟩
    intro p hp he
    apply hnot
    apply (successor_support hq).mpr
    exact ⟨p, by rwa [Nat.primeFactors_pow _ (by decide : 2 ≠ 0)], he⟩

end OMA.R_oeis_a386430_R1
