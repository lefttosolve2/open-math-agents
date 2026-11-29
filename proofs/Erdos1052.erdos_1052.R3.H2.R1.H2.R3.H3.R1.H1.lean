import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H1

Every unitary perfect number with at most five distinct prime factors has 2-adic valuation at
most 8.
-/

namespace OMA.Helpers

private theorem sum_all_unitary_divisors (n : ℕ) (hn : 0 < n) :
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

private theorem prod_pow_factorization_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

private theorem sub_prod_mem_unitary_divisors (n : ℕ) (hn : 0 < n) (T : Finset ℕ)
    (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (prod_pow_factorization_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

private theorem factorization_ne_zero_of_mem_primeFactors (n p : ℕ) (hp : p ∈ n.primeFactors) :
    n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

private theorem primeFactors_prod_pow_factorization (n : ℕ) (T : Finset ℕ)
    (hT : T ⊆ n.primeFactors) :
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
    refine ⟨hpP.1, ?_, prod_pow_factorization_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (factorization_ne_zero_of_mem_primeFactors n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

private theorem prod_pow_factorization_of_unitary_divisor (n : ℕ) (hn : 0 < n) (d : ℕ)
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

private theorem sum_unitary_divisors_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact sub_prod_mem_unitary_divisors n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact primeFactors_prod_pow_factorization n T hT
  · intro d hd
    exact prod_pow_factorization_of_unitary_divisor n hn d hd
  · intro T _
    rfl

private theorem unitary_perfect_prod_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← sum_unitary_divisors_eq_prod n h.2, sum_all_unitary_divisors n h.2, h.1]
  ring

private theorem eleven_le_of_prime_not_small (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2)
    (hS : p ∉ ({3, 5, 7} : Finset ℕ)) : 11 ≤ p := by
  by_contra hlt
  have hlt' : p < 11 := by omega
  interval_cases p <;> simp_all <;> norm_num at hp

private theorem odd_prime_prod_le (O : Finset ℕ) (hcard : O.card ≤ 4)
    (hO : ∀ p ∈ O, Nat.Prime p ∧ p ≠ 2) :
    ∏ p ∈ O, (1 + 1 / (p : ℚ)) ≤ 768 / 385 := by
  let S : Finset ℕ := {3, 5, 7}
  let A : Finset ℕ := O ∩ S
  let B : Finset ℕ := O \ S
  have hdisj : Disjoint B A :=
    Finset.disjoint_left.mpr fun p hpB hpA =>
      (Finset.mem_sdiff.mp hpB).2 (Finset.mem_inter.mp hpA).2
  have hunion : B ∪ A = O := Finset.sdiff_union_inter O S
  have hprod_split :
      ∏ p ∈ O, (1 + 1 / (p : ℚ)) =
      (∏ p ∈ B, (1 + 1 / (p : ℚ))) * (∏ p ∈ A, (1 + 1 / (p : ℚ))) := by
    rw [← hunion, Finset.prod_union hdisj]
  have hcard_split : B.card + A.card = O.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hA_sub : A ⊆ S := Finset.inter_subset_right
  have hS_card : S.card = 3 := by decide
  have hSA_card : (S \ A).card + A.card = 3 := by
    rw [Finset.card_sdiff_add_card_eq_card hA_sub, hS_card]
  have hB_card_le : B.card ≤ (S \ A).card + 1 := by omega
  have hB_bound : ∏ p ∈ B, (1 + 1 / (p : ℚ)) ≤ (12 / 11 : ℚ) ^ B.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p _
      positivity
    · intro p hp
      rw [Finset.mem_sdiff] at hp
      have h11 : 11 ≤ p := eleven_le_of_prime_not_small p (hO p hp.1).1 (hO p hp.1).2 hp.2
      have h11q : (11 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h11
      have hdiv : 1 / (p : ℚ) ≤ 1 / 11 := one_div_le_one_div_of_le (by norm_num) h11q
      linarith
  have hpow_le : (12 / 11 : ℚ) ^ B.card ≤ (12 / 11 : ℚ) ^ ((S \ A).card + 1) :=
    pow_le_pow_right₀ (by norm_num) hB_card_le
  have hSA_bound : (12 / 11 : ℚ) ^ (S \ A).card ≤ ∏ q ∈ S \ A, (1 + 1 / (q : ℚ)) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro _ _
      norm_num
    · intro q hq
      have hqS : q ∈ S := (Finset.mem_sdiff.mp hq).1
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hqS
      rcases hqS with rfl | rfl | rfl <;> norm_num
  have hA_nonneg : (0 : ℚ) ≤ ∏ p ∈ A, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hS_prod : (∏ q ∈ S, (1 + 1 / (q : ℚ))) * (12 / 11 : ℚ) = 768 / 385 := by
    simp only [S]
    norm_num
  have hstep1 :
      ∏ p ∈ B, (1 + 1 / (p : ℚ)) ≤ (∏ q ∈ S \ A, (1 + 1 / (q : ℚ))) * (12 / 11 : ℚ) := by
    calc ∏ p ∈ B, (1 + 1 / (p : ℚ))
        ≤ (12 / 11 : ℚ) ^ B.card := hB_bound
      _ ≤ (12 / 11 : ℚ) ^ ((S \ A).card + 1) := hpow_le
      _ = (12 / 11 : ℚ) ^ (S \ A).card * (12 / 11 : ℚ) := by rw [pow_succ]
      _ ≤ (∏ q ∈ S \ A, (1 + 1 / (q : ℚ))) * (12 / 11 : ℚ) :=
          mul_le_mul_of_nonneg_right hSA_bound (by norm_num)
  calc ∏ p ∈ O, (1 + 1 / (p : ℚ))
      = (∏ p ∈ B, (1 + 1 / (p : ℚ))) * (∏ p ∈ A, (1 + 1 / (p : ℚ))) := hprod_split
    _ ≤ ((∏ q ∈ S \ A, (1 + 1 / (q : ℚ))) * (12 / 11 : ℚ)) * (∏ p ∈ A, (1 + 1 / (p : ℚ))) :=
        mul_le_mul_of_nonneg_right hstep1 hA_nonneg
    _ = ((∏ q ∈ S \ A, (1 + 1 / (q : ℚ))) * (∏ p ∈ A, (1 + 1 / (p : ℚ)))) * (12 / 11 : ℚ) := by
        ring
    _ = (∏ q ∈ S, (1 + 1 / (q : ℚ))) * (12 / 11 : ℚ) := by
        rw [Finset.prod_sdiff hA_sub]
    _ = 768 / 385 := hS_prod

private theorem padicValNat_two_le_eight :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1.H1 := by
  intro n hn hcard
  by_contra hlt
  have h9val : 9 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfact2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2_mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hform := unitary_perfect_prod_formula n hn
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hS : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
    exact_mod_cast hform
  have hR : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast hself
  have hprod2 : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
    have hcongr : ∀ p ∈ n.primeFactors,
        (1 + 1 / ((p : ℚ) ^ n.factorization p)) =
        (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
      intro p hp
      have hp0 : (p : ℚ) ^ n.factorization p ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
      field_simp
      ring
    rw [Finset.prod_congr rfl hcongr, Finset.prod_div_distrib, hS, hR]
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp
  let O : Finset ℕ := n.primeFactors.erase 2
  have hsplit :
      (1 + 1 / ((2 : ℚ) ^ n.factorization 2)) *
      ∏ p ∈ O, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
    simpa [O] using (Finset.mul_prod_erase n.primeFactors
      (fun p => (1 + 1 / ((p : ℚ) ^ n.factorization p))) h2_mem).trans hprod2
  have hO_card : O.card ≤ 4 := by
    dsimp only [O]
    rw [Finset.card_erase_of_mem h2_mem]
    omega
  have hO_prime : ∀ p ∈ O, Nat.Prime p ∧ p ≠ 2 := by
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp),
      Finset.ne_of_mem_erase hp⟩
  have hO_le :
      ∏ p ∈ O, (1 + 1 / ((p : ℚ) ^ n.factorization p)) ≤ ∏ p ∈ O, (1 + 1 / (p : ℚ)) := by
    apply Finset.prod_le_prod
    · intro p _
      positivity
    · intro p hp
      have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
      have hp_pos : (0 : ℚ) < (p : ℚ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp_mem).pos
      have hp_le : (p : ℚ) ≤ (p : ℚ) ^ n.factorization p := by
        exact_mod_cast Nat.le_self_pow (factorization_ne_zero_of_mem_primeFactors n p hp_mem) p
      have hdiv : 1 / ((p : ℚ) ^ n.factorization p) ≤ 1 / (p : ℚ) :=
        one_div_le_one_div_of_le hp_pos hp_le
      linarith
  have hO_bound : ∏ p ∈ O, (1 + 1 / ((p : ℚ) ^ n.factorization p)) ≤ 768 / 385 :=
    le_trans hO_le (odd_prime_prod_le O hO_card hO_prime)
  have h2_pow : (512 : ℚ) ≤ (2 : ℚ) ^ n.factorization 2 := by
    have h9 : 9 ≤ n.factorization 2 := by omega
    calc (512 : ℚ) = (2 : ℚ) ^ 9 := by norm_num
      _ ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) h9
  have h2_bound : (1 + 1 / ((2 : ℚ) ^ n.factorization 2)) ≤ 513 / 512 := by
    have hdiv : 1 / ((2 : ℚ) ^ n.factorization 2) ≤ 1 / 512 :=
      one_div_le_one_div_of_le (by norm_num) h2_pow
    linarith
  have hO_nonneg : (0 : ℚ) ≤ ∏ p ∈ O, (1 + 1 / ((p : ℚ) ^ n.factorization p)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hprod_le :
      (1 + 1 / ((2 : ℚ) ^ n.factorization 2)) *
      ∏ p ∈ O, (1 + 1 / ((p : ℚ) ^ n.factorization p)) ≤ (513 / 512 : ℚ) * (768 / 385) :=
    mul_le_mul h2_bound hO_bound hO_nonneg (by norm_num)
  rw [hsplit] at hprod_le
  norm_num at hprod_le

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1.H1 :=
  OMA.Helpers.padicValNat_two_le_eight
