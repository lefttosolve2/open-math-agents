import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1
-- Credit: @cole-dexter
--
-- Shape of gcd(c, (2^a+1)/F) with F = 2^(2^v)+1, v = v_2(a), m = a / 2^v odd.
-- Compare factorizations prime by prime: v_q(gcd) = min(v_q c, v_q(2^a+1) - v_q F).
-- If q | F, lifting the exponent for (2^(2^v))^m + 1^m gives v_q(2^a+1) = v_q F + v_q m;
-- if q does not divide F then v_q F = 0.

namespace OMA.StepGcdShape

lemma fact_prod_pow (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (g : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ s, p ^ g p).factorization q = if q ∈ s then g q else 0 := by
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hs p hp).ne_zero),
    Finsupp.finsetSum_apply]
  have h1 : ∀ p ∈ s, (p ^ g p).factorization q = if p = q then g p else 0 := by
    intro p hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, (hs p hp).factorization,
      Finsupp.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']

lemma prod_pow_ne_zero (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (g : ℕ → ℕ) :
    (∏ p ∈ s, p ^ g p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hs p hp).ne_zero)

lemma main_identity (a c : ℕ) (ha : 0 < a) (hc : 0 < c) :
    Nat.gcd c ((2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1)) =
    (∏ p ∈ c.primeFactors.filter (fun p => p ∣ 2 ^ (2 ^ a.factorization 2) + 1),
        p ^ min (c.factorization p) ((ordCompl[2] a).factorization p)) *
    (∏ p ∈ c.primeFactors.filter (fun p => ¬ p ∣ 2 ^ (2 ^ a.factorization 2) + 1),
        p ^ min (c.factorization p) ((2 ^ a + 1).factorization p)) := by
  have ham : 2 ^ a.factorization 2 * ordCompl[2] a = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hmodd : Odd (ordCompl[2] a) := by
    have h2 : ¬ 2 ∣ ordCompl[2] a := Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
    exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h2)
  have hpow : 2 ^ a + 1 = (2 ^ 2 ^ a.factorization 2) ^ (ordCompl[2] a) + 1 ^ (ordCompl[2] a) := by
    rw [one_pow, ← pow_mul, ham]
  have hFdvd : 2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 := by
    rw [hpow]
    exact Odd.nat_add_dvd_pow_add_pow _ _ hmodd
  have hF2 : ¬ 2 ∣ 2 ^ (2 ^ a.factorization 2) + 1 := by
    intro h
    have h2 : 2 ∣ 2 ^ (2 ^ a.factorization 2) := dvd_pow_self 2 (pow_ne_zero _ (by norm_num))
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp h
    omega
  have hN0 : (2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1) ≠ 0 := by
    obtain ⟨N, hN⟩ := hFdvd
    rw [hN, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    rintro rfl
    simp at hN
  have hsA : ∀ p ∈ c.primeFactors.filter (fun p => p ∣ 2 ^ (2 ^ a.factorization 2) + 1),
      p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hsB : ∀ p ∈ c.primeFactors.filter (fun p => ¬ p ∣ 2 ^ (2 ^ a.factorization 2) + 1),
      p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hc.ne')
    (mul_ne_zero (prod_pow_ne_zero _ hsA _) (prod_pow_ne_zero _ hsB _))
  intro q
  by_cases hq : q.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]
  rw [Nat.factorization_gcd hc.ne' hN0, Finsupp.inf_apply,
    Nat.factorization_mul (prod_pow_ne_zero _ hsA _) (prod_pow_ne_zero _ hsB _),
    Finsupp.add_apply, fact_prod_pow _ hsA, fact_prod_pow _ hsB,
    Nat.factorization_div hFdvd, Finsupp.tsub_apply]
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  by_cases hqc : q ∣ c
  · by_cases hqF : q ∣ 2 ^ (2 ^ a.factorization 2) + 1
    · have hq2 : q ≠ 2 := fun e => hF2 (e ▸ hqF)
      have hqodd : Odd q := hq.odd_of_ne_two hq2
      have hqx : ¬ q ∣ 2 ^ 2 ^ a.factorization 2 := fun h =>
        hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      have hfact : Fact q.Prime := ⟨hq⟩
      have key := padicValNat.pow_add_pow hqodd (x := 2 ^ 2 ^ a.factorization 2) (y := 1)
        hqF hqx hmodd
      rw [← hpow] at key
      simp only [← Nat.factorization_def _ hq] at key
      rw [key]
      simp [hq, hqc, hc.ne', hqF]
    · have hz : (2 ^ (2 ^ a.factorization 2) + 1).factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hqF
      simp [hq, hqc, hc.ne', hqF, hz]
  · have hz : c.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqc
    simp [hqc, hz]

end OMA.StepGcdShape

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H3 := by
  intro a c ha hc
  exact OMA.StepGcdShape.main_identity a c ha hc
