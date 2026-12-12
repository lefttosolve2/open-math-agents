import OMAReductions.R_oeis_a068494_R1_H3_R1

-- Credit: @para1lel
-- Source: https://mathworld.wolfram.com/LehmersTotientProblem.html (totient quotient and prime-factor bounds)

namespace OMA.R_oeis_a068494_R1_H3_R1_H2_R1

private def factor (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

private theorem factor_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ factor p := by
  unfold factor
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  exact sub_nonneg.mpr ((inv_le_one₀ (by positivity)).2 hp')

private theorem factor_mono {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : factor p ≤ factor q := by
  unfold factor
  gcongr

private def correction (b : ℕ) (small : Finset ℕ) (p : ℕ) : ℚ :=
  if p ∈ small then factor p / factor b else 1

/-- Every included small prime contributes its exact Euler factor. Extend the
    small-prime correction to all eligible small primes for a lower bound. -/
private theorem boundedProduct {s small : Finset ℕ} {b count : ℕ} (hb : 2 ≤ b)
    (hsize : s.card ≤ count) (heligible : ∀ p ∈ s, p ∈ small ∨ b ≤ p)
    (hsmall : ∀ p ∈ small, 2 ≤ p ∧ p ≤ b) :
    factor b ^ count * (∏ p ∈ small, correction b small p) ≤ ∏ p ∈ s, factor p := by
  have hbpos : 0 < factor b := by
    have hb' : (1 : ℚ) < b := by exact_mod_cast (show 1 < b by omega)
    unfold factor
    exact sub_pos.mpr ((inv_lt_one₀ (by positivity)).2 hb')
  have hble : factor b ≤ 1 := by
    unfold factor
    exact sub_le_self _ (by positivity)
  have hcorr (p : ℕ) (hp : p ∈ small) : 0 ≤ correction b small p ∧ correction b small p ≤ 1 := by
    obtain ⟨hp2, hpb⟩ := hsmall p hp
    simp only [correction, if_pos hp]
    exact ⟨div_nonneg (factor_nonneg (by omega)) hbpos.le,
      (div_le_one hbpos).mpr (factor_mono (by omega) hpb)⟩
  have hprod : (∏ p ∈ small, correction b small p) ≤ ∏ p ∈ s, correction b small p := by
    calc
      _ ≤ ∏ p ∈ s.filter (· ∈ small), correction b small p :=
        Finset.prod_le_prod_of_subset_of_le_one (fun p hp => (Finset.mem_filter.mp hp).2)
          (fun p hp => (hcorr p hp).1) (fun p hp _ => (hcorr p hp).2)
      _ = _ := Finset.prod_subset (Finset.filter_subset _ _) (fun p hp hnot => by
        have h : p ∉ small := fun hs => hnot (Finset.mem_filter.mpr ⟨hp, hs⟩)
        simp [correction, h])
  calc
    _ ≤ factor b ^ s.card * (∏ p ∈ s, correction b small p) :=
      mul_le_mul (pow_le_pow_of_le_one hbpos.le hble hsize) hprod
        (Finset.prod_nonneg (fun p hp => (hcorr p hp).1)) (pow_nonneg hbpos.le _)
    _ = ∏ p ∈ s, factor b * correction b small p := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ _ := Finset.prod_le_prod (fun p _ => mul_nonneg hbpos.le (by
      by_cases hp : p ∈ small
      · exact (hcorr p hp).1
      · simp [correction, hp])) (fun p hp => by
      by_cases h : p ∈ small
      · rw [correction, if_pos h, mul_div_cancel₀ _ hbpos.ne']
      · rw [correction, if_neg h, mul_one]
        exact factor_mono (by omega) ((heligible p hp).resolve_left h))

private theorem oddPrimeFactor {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) :
    p.Prime ∧ 3 ≤ p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hne : p ≠ 2 := fun h => by
    subst p
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  exact ⟨hprime, by have := hprime.two_le; omega⟩

private theorem bound_without_three {n : ℕ} (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (hc : n.primeFactors.card ≤ 6) : (n : ℚ) / 2 < n.totient := by
  let small : Finset ℕ := {5, 7, 11, 13, 17}
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) : p ∈ small ∨ 19 ≤ p := by
    obtain ⟨hprime, hlo⟩ := oddPrimeFactor ho hp
    have hne : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    by_cases hhi : 19 ≤ p
    · exact Or.inr hhi
    · have hcases : ∀ q ∈ Finset.Ico 3 19, q.Prime → q ≠ 3 → q ∈ small := by decide
      exact Or.inl (hcases p (Finset.mem_Ico.mpr ⟨hlo, by omega⟩) hprime hne)
  have hsmall : ∀ p ∈ small, 2 ≤ p ∧ p ≤ 19 := by decide
  have hm := boundedProduct (b := 19) (by decide) hc hs hsmall
  have hval : (1 : ℚ) / 2 < factor 19 ^ 6 * (∏ p ∈ small, correction 19 small p) := by decide +kernel
  have hn : 0 < (n : ℚ) := by exact_mod_cast ho.pos
  rw [Nat.totient_eq_mul_prod_factors]
  have h := mul_lt_mul_of_pos_left (hval.trans_le hm) hn
  change (n : ℚ) / 2 < n * ∏ p ∈ n.primeFactors, factor p
  simpa only [div_eq_mul_inv, one_mul] using h

set_option maxRecDepth 6000 in
private theorem bound_odd {n : ℕ} (ho : Odd n)
    (hc : n.primeFactors.card ≤ 20) : (n : ℚ) / 4 < n.totient := by
  let small : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71}
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) : p ∈ small ∨ 73 ≤ p := by
    obtain ⟨hprime, hlo⟩ := oddPrimeFactor ho hp
    by_cases hhi : 73 ≤ p
    · exact Or.inr hhi
    · have hcases : ∀ q ∈ Finset.Ico 3 73, q.Prime → q ∈ small := by decide +kernel
      exact Or.inl (hcases p (Finset.mem_Ico.mpr ⟨hlo, by omega⟩) hprime)
  have hsmall : ∀ p ∈ small, 2 ≤ p ∧ p ≤ 73 := by decide
  have hm := boundedProduct (b := 73) (by decide) hc hs hsmall
  have hval : (1 : ℚ) / 4 < factor 73 ^ 20 * (∏ p ∈ small, correction 73 small p) := by decide +kernel
  have hn : 0 < (n : ℚ) := by exact_mod_cast ho.pos
  rw [Nat.totient_eq_mul_prod_factors]
  have h := mul_lt_mul_of_pos_left (hval.trans_le hm) hn
  change (n : ℚ) / 4 < n * ∏ p ∈ n.primeFactors, factor p
  simpa only [div_eq_mul_inv, one_mul] using h

private theorem quotient_lower {n k : ℕ} (hn : 2 < n) (hcomp : ¬ n.Prime)
    (heq : n - 1 = n.totient * k) : 2 ≤ k := by
  by_contra! hk
  have hpos : k ≠ 0 := fun h => by simp [h] at heq; omega
  have hkone : k = 1 := by omega
  rw [hkone, mul_one] at heq
  exact hcomp ((Nat.totient_eq_iff_prime (by omega : 0 < n)).mp heq.symm)

private theorem quotient_upper {n k c : ℕ} (hn : 2 < n)
    (heq : n-1 = n.totient*k) (hbound : (n : ℚ) < c*(n.totient : ℚ)) : k < c := by
  have hnat : n < c*n.totient := by exact_mod_cast hbound
  by_contra! hk
  have hmul := Nat.mul_le_mul_left n.totient hk
  rw [← heq, mul_comm n.totient c] at hmul
  omega

private theorem quotient_with_three {n k : ℕ} (hn : 2 < n) (hsq : Squarefree n)
    (h3 : 3 ∣ n) (heq : n-1 = n.totient*k) : (k : ZMod 3) = 1 := by
  have hprod : n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
      Nat.div_self (by omega : 0 < n), one_mul]
  have hnot : ¬ 3 ∣ n.totient := by
    intro hd
    have hn1 : 3 ∣ n-1 := heq ▸ hd.mul_right k
    omega
  have hm3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, by omega⟩
  let rest := n.primeFactors.erase 3
  have h2 : n.totient = 2 * ∏ p ∈ rest, (p-1) := by
    rw [hprod, ← Finset.mul_prod_erase _ _ hm3]
  have hrest (p : ℕ) (hp : p ∈ rest) : ((p-1 : ℕ) : ZMod 3) = 1 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hpos := hprime.two_le
    have hn0 : p % 3 ≠ 0 := fun h => hne
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have hn1 : p % 3 ≠ 1 := by
      intro h
      apply hnot
      rw [hprod]
      exact (show 3 ∣ p-1 by omega).trans (Finset.dvd_prod_of_mem _ hmem)
    have hmod : (p-1) % 3 = 1 := by omega
    exact (ZMod.natCast_eq_natCast_iff (p-1) 1 3).2 hmod
  have htot : (n.totient : ZMod 3) = 2 := by
    rw [h2, Nat.cast_mul, Nat.cast_prod, Finset.prod_congr rfl hrest]
    simp
  have hnz : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).2 h3
  have he : (n - 1 : ℕ) = n.totient * k := heq
  have hz := congrArg (fun x : ℕ => (x : ZMod 3)) he
  push_cast [Nat.one_le_of_lt hn] at hz
  rw [hnz, htot] at hz
  rw [show (0 : ZMod 3) - 1 = 2 * 1 by decide] at hz
  exact (mul_left_cancel₀ (by decide : (2 : ZMod 3) ≠ 0) hz).symm

/-- A remaining counterexample not divisible by three must have at least seven prime factors. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → Odd n → Squarefree n → ¬ 3 ∣ n →
  7 ≤ n.primeFactors.card → n % Nat.totient n = 1 → n.Prime

/-- A remaining counterexample divisible by three must have at least twenty-one prime factors. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → Odd n → Squarefree n → 3 ∣ n →
  21 ≤ n.primeFactors.card → n % Nat.totient n = 1 → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a068494_R1_H3_R1.H2 := by
  intro h1 h2 n hn ho hsq _ hmod
  by_contra hcomp
  let k := n / n.totient
  have heq : n-1 = n.totient*k := by
    have hd := Nat.mod_add_div n n.totient
    rw [hmod] at hd
    exact Nat.sub_eq_of_eq_add (by simpa [k, Nat.add_comm] using hd.symm)
  have hk := quotient_lower hn hcomp heq
  by_cases h3 : 3 ∣ n
  · by_cases hc : 21 ≤ n.primeFactors.card
    · exact hcomp (h2 n hn ho hsq h3 hc hmod)
    · have hb := bound_odd ho (by omega : n.primeFactors.card ≤ 20)
      have hku := quotient_upper (c := 4) hn heq (by norm_num; linarith)
      have hres := quotient_with_three hn hsq h3 heq
      have hmodk : k % 3 = 1 := (ZMod.natCast_eq_natCast_iff k 1 3).mp hres
      omega
  · by_cases hc : 7 ≤ n.primeFactors.card
    · exact hcomp (h1 n hn ho hsq h3 hc hmod)
    · have hb := bound_without_three ho h3 (by omega : n.primeFactors.card ≤ 6)
      have hku := quotient_upper (c := 2) hn heq (by norm_num; linarith)
      omega

end OMA.R_oeis_a068494_R1_H3_R1_H2_R1
