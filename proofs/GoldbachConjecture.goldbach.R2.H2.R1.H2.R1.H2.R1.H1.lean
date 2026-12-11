import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves `invTotient.prodPrimeFactors_one_add_of_squarefree` to establish
`1 / φ(d) = (1 / d) * ∑_{e ∣ d} 1 / φ(e)` for all squarefree `d ≥ 1`, and reduces the modular
weight sum to odd squarefree integers `3 ≤ d ≤ D`.
-/

namespace AuxGoldbachTotientDivisor

open Finset ArithmeticFunction
open scoped BigOperators

noncomputable def invTotientAF : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else 1 / (Nat.totient d : ℝ), by simp⟩

lemma isMultiplicative_invTotientAF : invTotientAF.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [invTotientAF], fun {a b} ha hb hab => ?_⟩
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [invTotientAF, coe_mk, ha, hb, hab0, ↓reduceIte, Nat.totient_mul hab, Nat.cast_mul]
  ring

lemma inv_totient_eq_inv_mul_sum_divisors {d : ℕ} (hd : Squarefree d) :
    1 / (Nat.totient d : ℝ) = (1 / (d : ℝ)) * ∑ e ∈ d.divisors, 1 / (Nat.totient e : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hphi_pos : (0 : ℝ) < Nat.totient d := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hsum_eq : (∑ e ∈ d.divisors, 1 / (Nat.totient e : ℝ)) = ∑ e ∈ d.divisors, invTotientAF e := by
    refine Finset.sum_congr rfl fun e he => ?_
    have he0 : e ≠ 0 := Nat.pos_of_mem_divisors he |>.ne'
    simp [invTotientAF, he0]
  rw [hsum_eq, ← isMultiplicative_invTotientAF.prodPrimeFactors_one_add_of_squarefree hd]
  have hprod_eq : (∏ p ∈ d.primeFactors, (1 + invTotientAF p)) =
      (∏ p ∈ d.primeFactors, (p : ℝ)) / (∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp0 : p ≠ 0 := hpp.ne_zero
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      linarith
    simp only [invTotientAF, coe_mk, hp0, ↓reduceIte, Nat.totient_prime hpp]
    rw [Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
    field_simp [hpm1_pos.ne']
    ring
  rw [hprod_eq]
  have hp_prod : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  have htot_rel := Nat.totient_mul_prod_primeFactors d
  -- Note: for squarefree d, d = ∏ p, so φ(d) * ∏ p = d * ∏ (p - 1) => φ(d) = ∏ (p - 1)!
  have hpm1_prod : (∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) = (Nat.totient d : ℝ) := by
    have hsq_p : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
    rw [hsq_p] at htot_rel
    have hphi_eq : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) :=
      Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd0) (by linarith [htot_rel])
    rw [hphi_eq, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  rw [hp_prod, hpm1_prod]
  field_simp [hd_pos.ne', hphi_pos.ne']

end AuxGoldbachTotientDivisor

open Finset ArithmeticFunction AuxGoldbachTotientDivisor in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n D he
  refine ⟨?_, ?_⟩
  · rw [Chebyshev.theta_eq_sum_primesLE_log n, Nat.primesLE_eq_filter_Icc_one n]
  · have hsq_eq :
        (∑ d ∈ (Finset.Icc 2 D).filter (fun d => d.Coprime n),
          |(moebius d : ℝ)| * Real.log (d : ℝ) / (Nat.totient d : ℝ)) =
        ∑ d ∈ (Finset.Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d),
          Real.log (d : ℝ) / (Nat.totient d : ℝ) := by
      have hf : (Finset.Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d) =
          ((Finset.Icc 2 D).filter (fun d => d.Coprime n)).filter Squarefree := by
        ext d; simp only [Finset.mem_filter, and_assoc]
      rw [hf, Finset.sum_filter (s := (Finset.Icc 2 D).filter (fun d => d.Coprime n))]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hsq
      · have hmu1 : |(moebius d : ℝ)| = 1 := by
          rw [← Int.cast_abs, abs_moebius_eq_one_of_squarefree hsq, Int.cast_one]
        rw [hmu1, one_mul]
      · simp [moebius_eq_zero_of_not_squarefree hsq]
    rw [hsq_eq]
    have hsub : (Finset.Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d) ⊆
        (Finset.Icc 3 D).filter (fun d => Odd d ∧ Squarefree d) := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      rcases hd with ⟨⟨hd2, hdD⟩, hcop, hsq⟩
      have hnot2 : ¬ 2 ∣ d := by
        intro h2d
        have hg : 2 ∣ Nat.gcd d n := Nat.dvd_gcd h2d he.two_dvd
        rw [hcop] at hg
        omega
      have hodd : Odd d := by
        rw [Nat.odd_iff]
        rw [Nat.dvd_iff_mod_eq_zero] at hnot2
        omega
      have hd_ne2 : d ≠ 2 := by
        rintro rfl
        exact hnot2 (dvd_refl 2)
      exact ⟨⟨by omega, hdD⟩, hodd, hsq⟩
    have hle1 : (∑ d ∈ (Finset.Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d),
          Real.log (d : ℝ) / (Nat.totient d : ℝ)) ≤
        ∑ d ∈ (Finset.Icc 3 D).filter (fun d => Odd d ∧ Squarefree d),
          Real.log (d : ℝ) / (Nat.totient d : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))) (by positivity)
    refine hle1.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    rw [div_eq_mul_one_div, inv_totient_eq_inv_mul_sum_divisors hd.2.2]
    ring
