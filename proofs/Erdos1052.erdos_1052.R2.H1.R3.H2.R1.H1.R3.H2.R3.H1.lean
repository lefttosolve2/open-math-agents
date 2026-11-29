import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R3.H1

Credit: @DPS0340
-/

namespace W28P_Erdos1052_R2H1R3H2R1H1R3H2R3H1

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

private lemma one_add_sum_le_prod_one_add (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
    have ih' := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hsum_nn : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R3.H1 := by
  intro n hn
  have hn_pos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hprod := upn_euler_prod n hn
  have hfac_n : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hprod_rat : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
    have hq_lhs : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℚ) = (2 * n : ℚ) := by
      exact_mod_cast hprod
    have hq_den : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) = (n : ℚ) := by
      exact_mod_cast hfac_n
    have hn_q_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn_pos
    have hdiv : (∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p))) *
        (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) =
        ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by
        exact pow_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos) _
      field_simp [hp_pos.ne']
      ring
    have hq_lhs' : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p))) = 2 * (n : ℚ) := by
      simpa [Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hq_lhs
    rw [hq_den, hq_lhs'] at hdiv
    nlinarith
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hP_sub : P ⊆ n.primeFactors := Finset.filter_subset _ _
  have hP_prod_le : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ 2 := by
    have hcongr : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = ∏ p ∈ P, (1 + 1 / ((p : ℚ) ^ n.factorization p)) :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hcongr, ← hprod_rat, ← Finset.prod_sdiff hP_sub]
    have h1 : 1 ≤ ∏ p ∈ n.primeFactors \ P, (1 + 1 / ((p : ℚ) ^ n.factorization p)) :=
      Finset.one_le_prod fun p _ => by
        have : (0 : ℚ) ≤ 1 / ((p : ℚ) ^ n.factorization p) := by positivity
        linarith
    have h2 : 0 ≤ ∏ p ∈ P, (1 + 1 / ((p : ℚ) ^ n.factorization p)) :=
      Finset.prod_nonneg fun p _ => by positivity
    nlinarith
  have hbern := one_add_sum_le_prod_one_add P (fun p => 1 / (p : ℚ)) (fun p _ => by positivity)
  linarith

end W28P_Erdos1052_R2H1R3H2R1H1R3H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R3.H1 :=
  W28P_Erdos1052_R2H1R3H2R1H1R3H2R3H1.sol
