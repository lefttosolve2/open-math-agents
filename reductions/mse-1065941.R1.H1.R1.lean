import OMAReductions.R_mse_1065941_R1

/-!
A composite Lehmer candidate divisible by 3 has all its other prime factors
congruent to 5 modulo 6, and its quotient `(n - 1) / n.totient` is 1 modulo 3.
Bounding its Euler product with the eligible primes below 600 rules out at
most 197 prime factors, and at most 533 if the quotient exceeds 4.
These elementary bounds formalize a finite part of the restriction: Hagis
(1988) proved at least 298848 prime factors in the divisible-by-three case.
-/

namespace OMA.R_mse_1065941_R1_H1_R1

open Finset

-- The Euler-product comparison follows @para1lel's reduction in
-- https://github.com/lefttosolve2/open-math-agents/pull/248839.
private def factor (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

private theorem factor_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ factor p := by
  unfold factor
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  exact sub_nonneg.mpr ((inv_le_one₀ (by positivity)).2 hp')

private theorem factor_mono {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : factor p ≤ factor q := by
  unfold factor
  gcongr

private def small : Finset ℕ := (range 600).filter fun p =>
  p = 3 ∨ (p % 6 = 5 ∧ p.minFac = p)

private def correction (p : ℕ) : ℚ := if p ∈ small then factor p / factor 600 else 1

private theorem small_bounds {p : ℕ} (hp : p ∈ small) : 2 ≤ p ∧ p ≤ 600 := by
  have h := mem_filter.mp hp
  have := mem_range.mp h.1
  obtain h3 | ⟨h6, _⟩ := h.2 <;> omega

private theorem bounded_product {s : Finset ℕ} {count : ℕ} (hsize : s.card ≤ count)
    (heligible : ∀ p ∈ s, p ∈ small ∨ 600 ≤ p) :
    factor 600 ^ count * (∏ p ∈ small, correction p) ≤ ∏ p ∈ s, factor p := by
  have hbpos : 0 < factor 600 := by norm_num [factor]
  have hble : factor 600 ≤ 1 := by norm_num [factor]
  have hcorr (p : ℕ) (hp : p ∈ small) : 0 ≤ correction p ∧ correction p ≤ 1 := by
    obtain ⟨hp2, hpb⟩ := small_bounds hp
    simp only [correction, if_pos hp]
    exact ⟨div_nonneg (factor_nonneg (by omega)) hbpos.le,
      (div_le_one hbpos).mpr (factor_mono (by omega) hpb)⟩
  have hprod : (∏ p ∈ small, correction p) ≤ ∏ p ∈ s, correction p := by
    calc
      _ ≤ ∏ p ∈ s.filter (· ∈ small), correction p :=
        prod_le_prod_of_subset_of_le_one (fun p hp => (mem_filter.mp hp).2)
          (fun p hp => (hcorr p hp).1) (fun p hp _ => (hcorr p hp).2)
      _ = _ := prod_subset (filter_subset _ _) (fun p hp hnot => by
        have h : p ∉ small := fun hs => hnot (mem_filter.mpr ⟨hp, hs⟩)
        simp [correction, h])
  calc
    _ ≤ factor 600 ^ s.card * (∏ p ∈ s, correction p) :=
      mul_le_mul (pow_le_pow_of_le_one hbpos.le hble hsize) hprod
        (prod_nonneg (fun p hp => (hcorr p hp).1)) (pow_nonneg hbpos.le _)
    _ = ∏ p ∈ s, factor 600 * correction p := by rw [prod_mul_distrib, prod_const]
    _ ≤ _ := prod_le_prod (fun p _ => mul_nonneg hbpos.le (by
      by_cases hp : p ∈ small
      · exact (hcorr p hp).1
      · simp [correction, hp])) (fun p hp => by
      by_cases h : p ∈ small
      · rw [correction, if_pos h, mul_div_cancel₀ _ hbpos.ne']
      · rw [correction, if_neg h, mul_one]
        exact factor_mono (by omega) ((heligible p hp).resolve_left h))

-- The residue argument for the quotient also appears in @para1lel's reduction.
private theorem residues {n k : ℕ} (ho : Odd n) (hn : 1 < n) (hsq : Squarefree n)
    (h3 : 3 ∣ n) (heq : n - 1 = n.totient * k) :
    (∀ p ∈ n.primeFactors, p = 3 ∨ p % 6 = 5) ∧ k % 3 = 1 := by
  have hprod : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
      Nat.div_self (by omega : 0 < n), one_mul]
  have hnot : ¬ 3 ∣ n.totient := by
    intro hd
    have hn1 : 3 ∣ n - 1 := heq ▸ hd.mul_right k
    omega
  have hres : ∀ p ∈ n.primeFactors, p = 3 ∨ p % 6 = 5 := by
    intro p hp
    by_cases h3p : p = 3
    · exact Or.inl h3p
    right
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hodd : p % 2 = 1 := by
      apply Nat.odd_iff.mp
      apply hprime.odd_of_ne_two
      intro h
      exact ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hn0 : p % 3 ≠ 0 := fun h => h3p
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have hn1 : p % 3 ≠ 1 := by
      intro h
      apply hnot
      rw [hprod]
      exact (show 3 ∣ p - 1 by omega).trans (dvd_prod_of_mem _ hp)
    omega
  have hm3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hsq.ne_zero⟩
  have hrest (p : ℕ) (hp : p ∈ n.primeFactors.erase 3) : ((p - 1 : ℕ) : ZMod 3) = 1 := by
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    have hmod := (hres p hmem).resolve_left hne
    have := (Nat.prime_of_mem_primeFactors hmem).two_le
    apply (ZMod.natCast_eq_natCast_iff (p - 1) 1 3).2
    change (p - 1) % 3 = 1
    omega
  have htot : (n.totient : ZMod 3) = 2 := by
    rw [hprod, ← mul_prod_erase _ _ hm3, Nat.cast_mul, Nat.cast_prod, prod_congr rfl hrest]
    simp
  have hz := congrArg (fun x : ℕ => (x : ZMod 3)) heq
  push_cast [show 1 ≤ n by omega] at hz
  rw [(ZMod.natCast_eq_zero_iff n 3).2 h3, htot, show (0 : ZMod 3) - 1 = 2 * 1 by decide] at hz
  exact ⟨hres, (ZMod.natCast_eq_natCast_iff k 1 3).mp
    (mul_left_cancel₀ (by decide : (2 : ZMod 3) ≠ 0) hz).symm⟩

private theorem quotient_lt {n k count c : ℕ} (hn : 1 < n)
    (heq : n - 1 = n.totient * k) (hsize : n.primeFactors.card ≤ count)
    (hres : ∀ p ∈ n.primeFactors, p = 3 ∨ p % 6 = 5) (hc : 0 < c)
    (hval : (1 : ℚ) / c < factor 600 ^ count * (∏ p ∈ small, correction p)) : k < c := by
  have heligible (p : ℕ) (hp : p ∈ n.primeFactors) : p ∈ small ∨ 600 ≤ p := by
    by_cases h : 600 ≤ p
    · exact Or.inr h
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),
        (hres p hp).imp_right fun hm => ⟨hm, (Nat.prime_of_mem_primeFactors hp).minFac_eq⟩⟩)
  have hb := hval.trans_le (bounded_product hsize heligible)
  have hnq : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hcq : 0 < (c : ℚ) := by exact_mod_cast hc
  have ht : (n : ℚ) / c < n.totient := by
    rw [Nat.totient_eq_mul_prod_factors]
    change (n : ℚ) / c < n * ∏ p ∈ n.primeFactors, factor p
    simpa only [div_eq_mul_inv, one_mul] using mul_lt_mul_of_pos_left hb hnq
  have hnat : n < n.totient * c := by exact_mod_cast (div_lt_iff₀ hcq).mp ht
  by_contra! hk
  have hmul := Nat.mul_le_mul_left n.totient hk
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1200000 in
private theorem bound_four : (1 : ℚ) / 4 < factor 600 ^ 197 * (∏ p ∈ small, correction p) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1200000 in
private theorem bound_seven : (1 : ℚ) / 7 < factor 600 ^ 533 * (∏ p ∈ small, correction p) := by
  decide +kernel

/-- The remaining quotient-four case has at least 198 prime factors. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 1 < n → Squarefree n → 3 ∣ n →
  198 ≤ n.primeFactors.card → n - 1 = n.totient * 4 → n.Prime

/-- The remaining larger quotients are 1 modulo 3 and require at least 534 prime factors. -/
def H2 : Prop := ∀ n k : ℕ, Odd n → 1 < n → Squarefree n → 3 ∣ n →
  534 ≤ n.primeFactors.card → 7 ≤ k → k % 3 = 1 → n - 1 = n.totient * k → n.Prime

theorem main : H1 → H2 → OMA.R_mse_1065941_R1.H1 := by
  intro h1 h2 n ho hn hsq h3 hd
  obtain ⟨k, heq⟩ := hd
  by_contra hnprime
  have hk1 : k ≠ 1 := by
    intro hk
    rw [hk, mul_one] at heq
    exact hnprime ((Nat.totient_eq_iff_prime (by omega : 0 < n)).mp heq.symm)
  obtain ⟨hres, hk3⟩ := residues ho hn hsq h3 heq
  by_cases hk4 : k = 4
  · subst k
    have hcard : 198 ≤ n.primeFactors.card := by
      by_contra! h
      have hlt := quotient_lt (c := 4) hn heq (show n.primeFactors.card ≤ 197 by omega)
        hres (by decide) bound_four
      exact (Nat.lt_irrefl 4) hlt
    exact hnprime (h1 n ho hn hsq h3 hcard heq)
  · have hk7 : 7 ≤ k := by omega
    have hcard : 534 ≤ n.primeFactors.card := by
      by_contra! h
      have hlt := quotient_lt (c := 7) hn heq (show n.primeFactors.card ≤ 533 by omega)
        hres (by decide) bound_seven
      exact (not_lt_of_ge hk7) hlt
    exact hnprime (h2 n k ho hn hsq h3 hcard hk7 hk3 heq)

end OMA.R_mse_1065941_R1_H1_R1
