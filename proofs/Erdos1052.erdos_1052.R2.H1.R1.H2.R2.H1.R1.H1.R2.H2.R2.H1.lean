import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1.R2.H2.R2.H1

Credit: @DPS0340
-/

namespace W31P_Erdos1052_R2H1R1H2R2H1R1H1R2H2R2H1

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

private lemma euler_prod (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hsp : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [Finset.prod_one_add]
    symm
    apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    · intro T hT; exact sub_mem n h.2 T (Finset.mem_powerset.1 hT)
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Finset.mem_powerset.2 (Nat.primeFactors_mono hd.1.1 h.2.ne')
    · intro T hT; exact pf_prod n T (Finset.mem_powerset.1 hT)
    · intro d hd; exact right_inv n h.2 d hd
    · intro T _; rfl
  rw [← hsp, sum_all_unitary n h.2, h.1]; ring

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R2.H1 := by
  intro n hn
  have hprod := euler_prod n hn
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := by
    by_contra hndvd
    have h2n : ¬ 2 ∣ 2 * n / 2 := by simpa using hndvd
    have hne1 : n ≠ 1 := by
      rintro rfl
      have := hprod; norm_num at this
    obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hne1
    have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp.1, hp.2, hpos.ne'⟩
    have hp2 : p ≠ 2 := by rintro rfl; exact hndvd hp.2
    have hodd : Odd p := hp.1.odd_of_ne_two hp2
    have h2p : 2 ∣ 1 + p ^ n.factorization p := (odd_one.add_odd hodd.pow).two_dvd
    have hcard_ge : 1 ≤ n.primeFactors.card := Finset.card_pos.2 ⟨p, hpf⟩
    have hpow2 : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← hprod, ← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => by
        have hq' := Nat.mem_primeFactors.1 hq
        have hq2 : q ≠ 2 := by rintro rfl; exact hndvd hq'.2.1
        exact (odd_one.add_odd (hq'.1.odd_of_ne_two hq2).pow).two_dvd
    by_cases h1 : n.primeFactors.card = 1
    · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.1 h1
      have hq_mem : q ∈ n.primeFactors := by rw [hq_eq]; exact Finset.mem_singleton_self q
      have hprod1 : 1 + q ^ n.factorization q = 2 * n := by
        rw [hq_eq, Finset.prod_singleton] at hprod; exact hprod
      have hqpow : q ^ n.factorization q = n := by
        have hrec := Nat.prod_primeFactors_pow_factorization hpos.ne'
        rw [hq_eq, Finset.prod_singleton] at hrec; exact hrec.symm
      omega
    · have hge2 : 2 ≤ n.primeFactors.card := by omega
      have h4dvd : 4 ∣ 2 * n := dvd_trans (by change 2 ^ 2 ∣ 2 ^ n.primeFactors.card; exact Nat.pow_dvd_pow 2 hge2) hpow2
      obtain ⟨k, hk⟩ := h4dvd
      exact hndvd ⟨k, by omega⟩
  have ha_eq : padicValNat 2 n = n.factorization 2 :=
    (Nat.factorization_def n Nat.prime_two).symm
  have ha_pos : 0 < padicValNat 2 n := by
    rw [ha_eq]
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos.ne' h2dvd
  refine ⟨ha_pos, ?_⟩
  rw [ha_eq]
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hdvd2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hprod, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2mul : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
  rw [h2mul] at hdvd2n
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
  exact hcop.dvd_of_dvd_mul_left hdvd2n

end W31P_Erdos1052_R2H1R1H2R2H1R1H1R2H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R2.H1 :=
  W31P_Erdos1052_R2H1R1H2R2H1R1H1R2H2R2H1.sol
