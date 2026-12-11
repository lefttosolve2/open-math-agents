import OMAReductions.R_oeis_a228947_R1_H3_R1_H1_R1

-- Reduction oeis-a228947.R1.H3.R1.H1.R1.H1.R1 of step oeis-a228947.R1.H3.R1.H1.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a228947_R1_H3_R1_H1_R1_H1_R1

open scoped BigOperators

private abbrev v3 (n : ℕ) : ℕ := n.factorization 3

private def contributors (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1

private def weight (m p : ℕ) : ℕ :=
  if p % 3 = 1 then v3 (2 * m.factorization p + 1) else 0

private theorem three_prime : Nat.Prime 3 := by decide

private theorem geom_pos (p k : ℕ) : 0 < ∑ i ∈ Finset.range (k + 1), p ^ i := by
  have h := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.succ_pos k) : 0 ∈ Finset.range (k + 1))
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa only [pow_zero] using h)

private theorem geom_valuation (p k : ℕ) (hp : 1 < p) :
    v3 (∑ i ∈ Finset.range (2 * k + 1), p ^ i) =
      if p % 3 = 1 then v3 (2 * k + 1) else 0 := by
  let S := ∑ i ∈ Finset.range (2 * k + 1), p ^ i
  change v3 S = _
  by_cases h : p % 3 = 1
  · rw [if_pos h]
    let _ : Fact (Nat.Prime 3) := ⟨three_prime⟩
    have hdiv : 3 ∣ p - 1 := by omega
    have hnot : ¬ 3 ∣ p := by omega
    have hpow := padicValNat.pow_sub_pow (p := 3) (x := p) (y := 1)
      (by decide : Odd 3) hp hdiv hnot (n := 2 * k + 1) (by omega)
    have hprod : S * (p - 1) = p ^ (2 * k + 1) - 1 :=
      geom_sum_mul_of_one_le (Nat.le_of_lt hp) _
    rw [← Nat.factorization_def _ three_prime, ← Nat.factorization_def _ three_prime,
      ← Nat.factorization_def _ three_prime, one_pow, ← hprod,
      Nat.factorization_mul (geom_pos p (2 * k)).ne' (by omega), Finsupp.add_apply] at hpow
    change v3 S + v3 (p - 1) = v3 (p - 1) + v3 (2 * k + 1) at hpow
    omega
  · rw [if_neg h]
    have hm : S % 3 = 1 := by
      exact OMA.R_oeis_a228947_R1_H3_R1_H1_R1.AuxW4.geom_even_mod_three (by omega) k
    exact Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 3 ∣ S)

private theorem sigma_valuation {m : ℕ} (hm : m ≠ 0) :
    v3 (ArithmeticFunction.sigma 1 (m ^ 2)) = ∑ p ∈ m.primeFactors, weight m p := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (pow_ne_zero 2 hm), Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0)]
  simp only [Nat.mul_one, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  unfold v3
  rw [Nat.factorization_prod_apply (fun p _ => (geom_pos p (2 * m.factorization p)).ne')]
  apply Finset.sum_congr rfl
  intro p hp
  exact geom_valuation p _ (Nat.prime_of_mem_primeFactors hp).one_lt

private theorem rhs_valuation {m : ℕ} (hm : m ≠ 0) (h3 : 3 ∣ m)
    (hc : 2 ≤ (contributors m).card) : v3 (m ^ 2 + Nat.totient (m ^ 2)) = 2 * v3 m := by
  classical
  have hm3 : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨three_prime, h3, hm⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < (contributors m).card)
  obtain ⟨hpm, hp1, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqm, hq1, _⟩ := Finset.mem_filter.mp hq
  have hp3 : p ≠ 3 := by omega
  have hq3 : q ≠ 3 := by omega
  let K (r : ℕ) := r ^ (m.factorization r - 1) * (r - 1)
  have hK (r : ℕ) (hr : r ∈ m.primeFactors) : K r ≠ 0 := by
    have hpr := Nat.prime_of_mem_primeFactors hr
    exact mul_ne_zero (pow_ne_zero _ hpr.ne_zero) (by have := hpr.one_lt; omega)
  have hK3 : v3 (K 3) = v3 m - 1 := by
    have hTwo : (2 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    change (3 ^ (v3 m - 1) * 2).factorization 3 = v3 m - 1
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0))
      (by decide : (2 : ℕ) ≠ 0), Finsupp.add_apply,
      Nat.factorization_pow_self three_prime, hTwo, Nat.add_zero]
  have hKp : 1 ≤ v3 (K p) := (three_prime.dvd_iff_one_le_factorization (hK p hpm)).mp
    (dvd_mul_of_dvd_right (by omega : 3 ∣ p - 1) _)
  have hKq : 1 ≤ v3 (K q) := (three_prime.dvd_iff_one_le_factorization (hK q hqm)).mp
    (dvd_mul_of_dvd_right (by omega : 3 ∣ q - 1) _)
  have hThree : {3, p, q} ⊆ m.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact hm3
    · exact hpm
    · exact hqm
  have hsum := Finset.sum_le_sum_of_subset (f := fun r => v3 (K r)) hThree
  simp only [Finset.sum_insert (show 3 ∉ ({p, q} : Finset ℕ) by simp [Ne.symm hp3, Ne.symm hq3]),
    Finset.sum_insert (show p ∉ ({q} : Finset ℕ) by simp [hpq]), Finset.sum_singleton] at hsum
  have hphi : v3 (Nat.totient m) = ∑ r ∈ m.primeFactors, v3 (K r) := by
    rw [Nat.totient_eq_prod_factorization hm, Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.factorization_prod_apply hK
  have hmPos := Nat.pos_of_ne_zero hm
  have he := (three_prime.dvd_iff_one_le_factorization hm).mp h3
  have hphiSq : 2 * v3 m + 1 ≤ v3 (Nat.totient (m ^ 2)) := by
    rw [OMA.R_oeis_a228947_R1_H3_R1_H1_R1.AuxW7.totient_sq]
    unfold v3 at hphi hK3 hKp hKq hsum ⊢
    rw [Nat.factorization_mul hm (Nat.totient_pos.mpr hmPos).ne', Finsupp.add_apply, hphi]
    omega
  have hmSq : v3 (m ^ 2) = 2 * v3 m := by
    simp only [v3, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hφ := (Nat.totient_pos.mpr (pow_pos hmPos 2)).ne'
  have hpow := three_prime.pow_dvd_iff_le_factorization (k := 2 * v3 m + 1) hφ
  have hdiv := hpow.mpr hphiSq
  have hnz : m ^ 2 + Nat.totient (m ^ 2) ≠ 0 := by positivity
  have hlower : 2 * v3 m ≤ v3 (m ^ 2 + Nat.totient (m ^ 2)) := by
    apply (three_prime.pow_dvd_iff_le_factorization hnz).mp
    exact dvd_add ((three_prime.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm)).mpr hmSq.ge)
      ((pow_dvd_pow 3 (by omega : 2 * v3 m ≤ 2 * v3 m + 1)).trans hdiv)
  by_contra! hgt
  have hs := (three_prime.pow_dvd_iff_le_factorization hnz).mpr
    (show 2 * v3 m + 1 ≤ v3 (m ^ 2 + Nat.totient (m ^ 2)) by omega)
  have hbad := (three_prime.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm)).mp
    ((Nat.dvd_add_iff_left hdiv).mpr hs)
  unfold v3 at hmSq hbad
  omega

private theorem count_le_weight (m : ℕ) :
    (contributors m).card ≤ ∑ p ∈ m.primeFactors, weight m p := by
  calc
    _ = ∑ _p ∈ contributors m, 1 := by simp
    _ ≤ ∑ p ∈ contributors m, weight m p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨_, hp1, hpExp⟩ := Finset.mem_filter.mp hp
      rw [weight, if_pos hp1]
      exact (three_prime.dvd_iff_one_le_factorization (by omega)).mp (by omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

-- At valuation one there are exactly two contributing primes, each with weight one.
def H1 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → v3 m = 1 →
    (contributors m).card = 2 → (∑ p ∈ m.primeFactors, weight m p) = 2 →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → 2 ≤ v3 m →
    2 ≤ (contributors m).card → (contributors m).card ≤ 2 * v3 m →
    (∑ p ∈ m.primeFactors, weight m p) = 2 * v3 m →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 m hOdd hcard hThree hContributors hEq
  have hm := hOdd.pos.ne'
  have hc : 2 ≤ (contributors m).card := hContributors
  have hWeight := sigma_valuation hm
  rw [hEq, rhs_valuation hm hThree hc] at hWeight
  have hCount := (count_le_weight m).trans hWeight.ge
  have hv := (three_prime.dvd_iff_one_le_factorization hm).mp hThree
  by_cases hone : v3 m = 1
  · exact h1 m hOdd hcard hone (by omega) (by omega) hEq
  · exact h2 m hOdd hcard (by omega) hc hCount hWeight.symm hEq

end OMA.R_oeis_a228947_R1_H3_R1_H1_R1_H1_R1
