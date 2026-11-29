import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1

Credit: @DPS0340
-/

namespace W25P_Erdos1052_R2H1R1H2R2H1R2H2R3H1

open scoped BigOperators

private lemma sum_all_unitary (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

private lemma prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

private lemma sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left; intro p hp
  apply Nat.Coprime.prod_right; intro q hq
  rw [Finset.mem_sdiff] at hq
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes (Nat.mem_primeFactors.1 (hT hp)).1 (Nat.mem_primeFactors.1 hq.1).1]
  rintro rfl; exact hq.2 hp

private lemma pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    have hne : n.factorization p ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd hpP.1 hpP.2.2 hpP.2.1).ne'
    refine ⟨hpP.1, ?_, prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p hne) (Finset.dvd_prod_of_mem _ hp)

private lemma right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

private lemma sum_eq_euler (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT; exact sub_mem n hn T (Finset.mem_powerset.1 hT)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Finset.mem_powerset.2 (Nat.primeFactors_mono hd.1.1 hn.ne')
  · intro T hT; exact pf_prod n T (Finset.mem_powerset.1 hT)
  · intro d hd; exact right_inv n hn d hd
  · intro T _; rfl

private lemma upn_euler_prod (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← sum_eq_euler n hn.2, sum_all_unitary n hn.2, hn.1]; ring

private lemma prime_sq_sources (q : ℕ) (hq : q.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ r ∈ s, f r ≠ 0) (hdvd : q ^ 2 ∣ ∏ r ∈ s, f r) :
    (∃ r ∈ s, q ^ 2 ∣ f r) ∨ (∃ r₁ ∈ s, ∃ r₂ ∈ s, r₁ ≠ r₂ ∧ q ∣ f r₁ ∧ q ∣ f r₂) := by
  have hprod_ne : ∏ r ∈ s, f r ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hsum : 2 ≤ ∑ r ∈ s, (f r).factorization q := by
    have hle := (hq.pow_dvd_iff_le_factorization hprod_ne).mp hdvd
    rwa [Nat.factorization_prod hf, Finsupp.finset_sum_apply] at hle
  by_cases h2 : ∃ r ∈ s, 2 ≤ (f r).factorization q
  · left
    obtain ⟨r, hr, hge⟩ := h2
    exact ⟨r, hr, (hq.pow_dvd_iff_le_factorization (hf r hr)).mpr hge⟩
  · right
    push Not at h2
    let A := s.filter (fun r => 1 ≤ (f r).factorization q)
    have hcard : 2 ≤ A.card := by
      have h1 : ∑ r ∈ s, (f r).factorization q ≤ ∑ _r ∈ A, 1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun r hr => ?_
        have hlt := h2 r hr
        split_ifs with h
        · omega
        · omega
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      omega
    obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    obtain ⟨hr₁s, h1⟩ := Finset.mem_filter.mp hr₁
    obtain ⟨hr₂s, h2'⟩ := Finset.mem_filter.mp hr₂
    exact ⟨r₁, hr₁s, r₂, hr₂s, hne,
      (hq.dvd_iff_one_le_factorization (hf r₁ hr₁s)).mpr h1,
      (hq.dvd_iff_one_le_factorization (hf r₂ hr₂s)).mpr h2'⟩

private lemma upn_supplier_dichotomy (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (q : ℕ) (hq : q.Prime) (hq2 : 2 ≤ n.factorization q) :
    (∃ r ∈ n.primeFactors.erase q, q ^ 2 ∣ 1 + r ^ n.factorization r) ∨
    (∃ r₁ ∈ n.primeFactors.erase q, ∃ r₂ ∈ n.primeFactors.erase q,
      r₁ ≠ r₂ ∧ q ∣ 1 + r₁ ^ n.factorization r₁ ∧ q ∣ 1 + r₂ ^ n.factorization r₂) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := upn_euler_prod n hn
  have hq_mem : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, (hq.dvd_iff_one_le_factorization hn0).mpr (by omega), hn0⟩
  have hq2_dvd_prod : q ^ 2 ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right ((hq.pow_dvd_iff_le_factorization hn0).mpr hq2) 2
  rw [← Finset.mul_prod_erase n.primeFactors (fun r => 1 + r ^ n.factorization r) hq_mem] at hq2_dvd_prod
  have hcop : Nat.Coprime (q ^ 2) (1 + q ^ n.factorization q) := by
    refine Nat.Coprime.pow_left 2 ?_
    rw [hq.coprime_iff_not_dvd]
    intro hd
    have hq_pow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    have h1 : q ∣ 1 := (Nat.dvd_add_left hq_pow).mp hd
    exact hq.not_dvd_one h1
  have hq2_erase : q ^ 2 ∣ ∏ r ∈ n.primeFactors.erase q, (1 + r ^ n.factorization r) :=
    hcop.dvd_of_dvd_mul_left hq2_dvd_prod
  exact prime_sq_sources q hq (n.primeFactors.erase q) (fun r => 1 + r ^ n.factorization r)
    (fun r _ => by positivity) hq2_erase

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R3.H1 := by
  intro n hn T hT p hpT q hqR huniq
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨hq_pf, _, hq_ne1⟩ := Finset.mem_filter.mp hqR
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hq_ge1 : 1 ≤ n.factorization q :=
    (hq_prime.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hq_pf)
  have hq_ge2 : 2 ≤ n.factorization q := by omega
  rcases upn_supplier_dichotomy n hn q hq_prime hq_ge2 with
    ⟨r, hr_er, hr_sq⟩ | ⟨r₁, hr₁_er, r₂, hr₂_er, hne12, hd1, hd2⟩
  · obtain ⟨hr_ne_q, hr_pf⟩ := Finset.mem_erase.mp hr_er
    by_cases hrT : r ∈ T
    · left
      have hr1 : n.factorization r = 1 := (Finset.mem_filter.mp (hT hrT)).2.2
      rw [hr1, pow_one, add_comm] at hr_sq
      have hr_eq_p : r = p := (huniq r hrT).mp (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hr_sq)
      rwa [← hr_eq_p]
    · right
      exact ⟨r, Finset.mem_sdiff.mpr ⟨hr_pf, hrT⟩, hr_ne_q,
        dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hr_sq⟩
  · obtain ⟨hr₁_ne_q, hr₁_pf⟩ := Finset.mem_erase.mp hr₁_er
    obtain ⟨hr₂_ne_q, hr₂_pf⟩ := Finset.mem_erase.mp hr₂_er
    by_cases hr₁T : r₁ ∈ T
    · by_cases hr₂T : r₂ ∈ T
      · have h1 := (Finset.mem_filter.mp (hT hr₁T)).2.2
        have h2 := (Finset.mem_filter.mp (hT hr₂T)).2.2
        rw [h1, pow_one, add_comm] at hd1
        rw [h2, pow_one, add_comm] at hd2
        have e1 : r₁ = p := (huniq r₁ hr₁T).mp hd1
        have e2 : r₂ = p := (huniq r₂ hr₂T).mp hd2
        exact absurd (e1.trans e2.symm) hne12
      · right
        exact ⟨r₂, Finset.mem_sdiff.mpr ⟨hr₂_pf, hr₂T⟩, hr₂_ne_q, hd2⟩
    · right
      exact ⟨r₁, Finset.mem_sdiff.mpr ⟨hr₁_pf, hr₁T⟩, hr₁_ne_q, hd1⟩

end W25P_Erdos1052_R2H1R1H2R2H1R2H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H2_R3.H1 :=
  W25P_Erdos1052_R2H1R1H2R2H1R2H2R3H1.sol
