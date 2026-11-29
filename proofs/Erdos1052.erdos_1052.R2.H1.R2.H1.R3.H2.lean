import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H2

The squared-radical bound is termwise from the exponents in `R`.  The rational
abundancy factorization gives the `4 / 3` pinching bounds using `odd_square_tail`,
and the displayed ratio is the balance equation after division by its positive
factors.
-/

namespace ProofR2H1R2H1R3H2

open OMA.R_Erdos1052_erdos_1052_R2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3.H2 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set c := ∏ q ∈ R, q ^ n.factorization q
  set b := 2 ^ n.factorization 2 * c
  set u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
  intro hS4 hR hbal
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hnpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  have h2dvdS : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    have h1 : ∏ _p ∈ S, (2 : ℕ) ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
      have hodd : Odd (p ^ n.factorization p) := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    simpa [Finset.prod_const] using h1
  have h2pow_2n : 2 ^ S.card ∣ 2 * n := by
    rw [← hsum]
    exact h2dvdS.trans (Finset.prod_dvd_prod_of_subset S n.primeFactors _ (Finset.filter_subset _ _))
  have ha3 : 3 ≤ n.factorization 2 := by
    have hv := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ S.card ≠ 0)
      (by positivity : 2 * n ≠ 0)).mpr h2pow_2n 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hv
    omega
  have hrad : (∏ q ∈ R, q) ^ 2 ≤ c := by
    have hcpos : 0 < c := by
      change 0 < ∏ q ∈ R, q ^ n.factorization q
      exact Finset.prod_pos fun q hq => pow_pos (hR q hq).1.pos _
    have hdvd : (∏ q ∈ R, q) ^ 2 ∣ c := by
      change (∏ q ∈ R, q) ^ 2 ∣ ∏ q ∈ R, q ^ n.factorization q
      rw [← Finset.prod_pow]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => pow_dvd_pow q (hR q hq).2.2
    exact Nat.le_of_dvd hcpos hdvd
  have hRterm : ∀ q ∈ R, 1 + ((q : ℚ) ^ n.factorization q)⁻¹ ≤ 1 + ((q : ℚ) ^ 2)⁻¹ := by
    intro q hq
    have hqpr : q.Prime := (hR q hq).1
    have hqe2 : 2 ≤ n.factorization q := (hR q hq).2.2
    have hqQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqpr.one_lt.le
    have hqQpos : (0 : ℚ) < (q : ℚ) := by linarith
    have hinv : ((q : ℚ) ^ n.factorization q)⁻¹ ≤ ((q : ℚ) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hqQpos) (pow_le_pow_right₀ hqQ hqe2)
    linarith
  have hRtail : (∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹)) ≤ 4 / 3 := by
    have ht := odd_square_tail R 3 (by decide) (fun q hq => by
      have hq3 : 3 ≤ q := (hR q hq).2.1
      exact ⟨hq3, (hR q hq).1.odd_of_ne_two (by omega)⟩)
    norm_num at ht
    exact ht
  have hRle : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 :=
    (Finset.prod_le_prod (fun _ _ => by positivity) hRterm).trans hRtail
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast hsum
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisjRS : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun p hpR hpS => ?_
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisjRS, ← mul_assoc] at hratio
  have hS1 : (∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS1] at hratio
  have heven : (1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 9 / 8 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 3)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha3)
    norm_num at hinv
    linarith
  have hRnn : 0 ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hSnn : 0 ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hprod12 : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 3 / 2 := by
    have hmul := mul_le_mul heven hRle hRnn (by norm_num : (0 : ℚ) ≤ 9 / 8)
    linarith
  have hSge : (4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    nlinarith only [hratio, hprod12, hSnn]
  have huQ0 : (u : ℚ) ≠ 0 := by
    have huN : 0 < u := by
      change 0 < (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
      exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => by positivity)
    exact_mod_cast huN.ne'
  have hspos : ∀ p ∈ S, (0 : ℚ) < p := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hprodSpos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := Finset.prod_pos hspos
  have hprodS0 : (∏ p ∈ S, (p : ℚ)) ≠ 0 := hprodSpos.ne'
  have hbalQ : (u : ℚ) * (∏ p ∈ S, (1 + (p : ℚ))) =
      (2 * (b : ℚ)) * (∏ p ∈ S, (p : ℚ)) := by
    have casted : ((u * ∏ p ∈ S, (1 + p) : ℕ) : ℚ) =
        ((2 * b * ∏ p ∈ S, p : ℕ) : ℚ) := by
      exact_mod_cast hbal
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using casted
  have hfactor : ∀ p ∈ S, 1 + (p : ℚ)⁻¹ = (1 + (p : ℚ)) / (p : ℚ) := by
    intro p hp
    field_simp [(hspos p hp).ne']
    ring
  have hratioeq : (2 * (b : ℚ)) / (u : ℚ) = ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    rw [Finset.prod_congr rfl hfactor, Finset.prod_div_distrib]
    field_simp [huQ0, hprodS0]
    linear_combination -hbalQ
  exact ⟨hrad, hRle, hratioeq, by rwa [hratioeq]⟩

end ProofR2H1R2H1R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3.H2 :=
  ProofR2H1R2H1R3H2.h2
