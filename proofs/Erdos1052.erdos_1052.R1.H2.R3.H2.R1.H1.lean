import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1
import Mathlib

/-!
# Proved Hypotheses for `Erdos1052.erdos_1052.R1.H2.R3.H2.{R1, R2, R3}`
-/

-- Credit: @DPS0340

namespace Scratch1052R1H2R3H2

open Finset
open scoped BigOperators

private lemma pow_mod_four_eq_one {p e : ℕ} (hp_odd : p % 2 = 1)
    (hcond : Even e ∨ p % 4 = 1) : p ^ e % 4 = 1 := by
  rcases hcond with ⟨m, rfl⟩ | hp4
  · have hsq : (p ^ 2) % 4 = 1 := by
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h1 | h3
      · rw [sq, Nat.mul_mod, h1]
      · rw [sq, Nat.mul_mod, h3]
    have hpow : p ^ (m + m) = (p ^ 2) ^ m := by ring
    rw [hpow, Nat.pow_mod, hsq, one_pow]
    rfl
  · rw [Nat.pow_mod, hp4, one_pow]
    rfl

theorem r1_h1 :
    ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
      (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp hp2 hcond
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hmod4 : (1 + p ^ e) % 4 = 2 := by
    have h1 := pow_mod_four_eq_one hp_odd hcond
    omega
  set q := (1 + p ^ e) / 2
  have hmul : 1 + p ^ e = 2 * q := by omega
  have hq_odd : ¬ 2 ∣ q := by omega
  have hq0 : q ≠ 0 := by omega
  rw [hmul, Nat.factorization_mul (by norm_num) hq0, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hq_odd]

theorem r1_h2 :
    ∀ (a : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),
      1 ≤ a → (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p) = 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p →
      ∑ p ∈ P, (1 + p ^ e p).factorization 2 = a + 1 := by
  intro a P e ha hP hbal
  have h2a_odd : ¬ 2 ∣ 1 + 2 ^ a := by
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have h2a_ne : 1 + 2 ^ a ≠ 0 := by positivity
  have hprod1_ne : ∏ p ∈ P, (1 + p ^ e p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hprod2_ne : ∏ p ∈ P, p ^ e p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hP p hp).1.ne_zero
  have hlhs : ((1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p)).factorization 2 =
      ∑ p ∈ P, (1 + p ^ e p).factorization 2 := by
    rw [Nat.factorization_mul h2a_ne hprod1_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h2a_odd, zero_add,
      Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  have hrhs : (2 ^ (a + 1) * ∏ p ∈ P, p ^ e p).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (by positivity) hprod2_ne, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_prod (fun p hp => pow_ne_zero _ (hP p hp).1.ne_zero),
      Finsupp.finsetSum_apply, Finset.sum_eq_zero (fun p hp => ?_), add_zero]
    rw [(hP p hp).1.factorization_pow, Finsupp.single_apply, if_neg (hP p hp).2]
  rw [← hlhs, hbal, hrhs]

private lemma dvd_three_of_mod3_two_odd {p e : ℕ} (hp3 : p % 3 = 2) (he : Odd e) :
    3 ∣ 1 + p ^ e := by
  rcases he with ⟨k, rfl⟩
  have hsq : (p ^ 2) % 3 = 1 := by
    rw [sq, Nat.mul_mod, hp3]
  have hpow : p ^ (2 * k + 1) = (p ^ 2) ^ k * p := by ring
  have hmod : (1 + p ^ (2 * k + 1)) % 3 = 0 := by
    rw [hpow, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp3]
    rfl
  exact Nat.dvd_of_mod_eq_zero hmod

theorem r2_h1 :
    ∀ p e : ℕ,
      (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
      ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  refine ⟨fun ⟨hp3, he⟩ => dvd_three_of_mod3_two_odd hp3 he, ?_⟩
  rintro (hp1 | ⟨hp2, ⟨k, rfl⟩⟩) hdvd
  · have hm : (1 + p ^ e) % 3 = 2 := by
      rw [Nat.add_mod, Nat.pow_mod, hp1, one_pow]
      rfl
    have hm0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  · have hsq : (p ^ 2) % 3 = 1 := by rw [sq, Nat.mul_mod, hp2]
    have hpow : p ^ (k + k) = (p ^ 2) ^ k := by ring
    have hm : (1 + p ^ (k + k)) % 3 = 2 := by
      rw [hpow, Nat.add_mod, Nat.pow_mod, hsq, one_pow]
      rfl
    have hm0 := Nat.mod_eq_zero_of_dvd hdvd
    omega

theorem r2_h2 :
    ∀ (P : Finset ℕ) (e : ℕ → ℕ),
      (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
        (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  calc
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
        = ∑ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, hp3, he⟩ := Finset.mem_filter.mp hp
      exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp
        (dvd_three_of_mod3_two_odd hp3 he)
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ P)

theorem r3_h1 :
    ∀ (a : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),
      1 ≤ a → (∀ p ∈ P, p.Prime) →
      (1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p) = 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p →
      1 + 2 ^ a ∣ ∏ p ∈ P, p ^ e p ∧
        ∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ a → q ∈ P := by
  intro a P e ha hP hbal
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) := by
    refine Nat.coprime_of_dvd fun q hq hq1 hq2 => ?_
    have hq_dvd2 : q ∣ 2 := hq.dvd_of_dvd_pow hq2
    have hq_eq2 : q = 2 := ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp hq_dvd2).symm
    subst hq_eq2
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hdvd_prod : 1 + 2 ^ a ∣ ∏ p ∈ P, p ^ e p := by
    refine hcop.dvd_of_dvd_mul_left ?_
    exact ⟨∏ p ∈ P, (1 + p ^ e p), hbal.symm⟩
  refine ⟨hdvd_prod, fun q hq hqa => ?_⟩
  obtain ⟨p, hpP, hqp_pow⟩ := (hq.prime.dvd_finsetProd_iff _).mp (hqa.trans hdvd_prod)
  have hqp : q ∣ p := hq.dvd_of_dvd_pow hqp_pow
  have hpq : p = q := ((hP p hpP).dvd_iff_eq hq.ne_one).mp hqp
  exact hpq ▸ hpP

theorem r3_h2 :
    ∀ (a : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),
      (1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p) = 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p →
      ∀ p ∈ P, 1 + p ^ e p ∣ 2 ^ (a + 1) * ∏ q ∈ P.erase p, q ^ e q := by
  intro a P e hbal p hp
  have hcop : Nat.Coprime (1 + p ^ e p) (p ^ e p) := by
    refine Nat.coprime_of_dvd fun r hr hr1 hr2 => ?_
    obtain ⟨u, hu⟩ := hr1
    obtain ⟨v, hv⟩ := hr2
    have hr_one : r ∣ 1 := ⟨u - v, by rw [Nat.mul_sub]; omega⟩
    exact hr.not_dvd_one hr_one
  have hdvd_lhs : 1 + p ^ e p ∣ (1 + 2 ^ a) * ∏ q ∈ P, (1 + q ^ e q) := by
    rw [← Finset.mul_prod_erase P _ hp]
    exact ⟨(1 + 2 ^ a) * ∏ q ∈ P.erase p, (1 + q ^ e q), by ring⟩
  have hdvd_rhs : 1 + p ^ e p ∣ p ^ e p * (2 ^ (a + 1) * ∏ q ∈ P.erase p, q ^ e q) := by
    have heq : p ^ e p * (2 ^ (a + 1) * ∏ q ∈ P.erase p, q ^ e q) =
        2 ^ (a + 1) * ∏ q ∈ P, q ^ e q := by
      rw [← Finset.mul_prod_erase P (fun q => q ^ e q) hp]
      ring
    rw [heq, ← hbal]
    exact hdvd_lhs
  exact hcop.dvd_of_dvd_mul_left hdvd_rhs

end Scratch1052R1H2R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H1 := Scratch1052R1H2R3H2.r1_h1
