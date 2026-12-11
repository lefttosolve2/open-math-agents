import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach.R2.H3.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Establishes the exact 3-way `(x, d, q)` ↔ `(q, r, x)` Buchstab bilinear arithmetic-progression identity.
-/

namespace AuxParityBuchstabAPSwap

open Finset ArithmeticFunction
open scoped BigOperators

lemma coprime_prime_div_of_squarefree {d q : ℕ} (hd : Squarefree d) (hqp : q.Prime) (hq : q ∣ d) :
    Nat.Coprime q (d / q) := by
  have hmul : q * (d / q) = d := Nat.mul_div_cancel' hq
  refine hqp.coprime_iff_not_dvd.mpr fun h2 => ?_
  obtain ⟨c, hc⟩ := h2
  have hsq_dvd : q * q ∣ d := ⟨c, by rw [← hmul, hc]; ring⟩
  exact hqp.ne_one (Nat.isUnit_iff.mp (hd q hsq_dvd))

lemma squarefree_div_of_dvd {d q : ℕ} (hd : Squarefree d) (hq : q ∣ d) :
    Squarefree (d / q) := by
  have hmul : q * (d / q) = d := Nat.mul_div_cancel' hq
  rw [← hmul] at hd
  exact hd.of_mul_right

lemma coprime_sub_of_coprime {n x : ℕ} (hxle : x ≤ n) (hcop : Nat.Coprime x n) :
    Nat.Coprime (n - x) n := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  refine Nat.eq_one_of_dvd_one ?_
  rw [← hcop]
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (n - x) n)
  have hg1 : Nat.gcd (n - x) n ∣ n - x := Nat.gcd_dvd_left (n - x) n
  have hg2 : Nat.gcd (n - x) n ∣ n := Nat.gcd_dvd_right (n - x) n
  have hadd : n = (n - x) + x := (Nat.sub_add_cancel hxle).symm
  have hg3 : Nat.gcd (n - x) n ∣ (n - x) + x := by
    conv_rhs => rw [← hadd]
    exact hg2
  exact (Nat.dvd_add_right hg1).mp hg3

lemma inner_divisor_eq_qr_sum {n D x : ℕ} (he : Even n) (hxle : x ≤ n - 2) (hn_pos : 4 ≤ n)
    (hcop_xn : Nat.Coprime x n) :
    (∑ d ∈ (n - x).divisors.filter (fun d => D < d ∧ Squarefree d),
      ∑ q ∈ d.primeFactors.filter (fun q => q ≤ D),
        (moebius (d / q) : ℝ) * Real.log (q : ℝ)) =
    ∑ q ∈ (Finset.Icc 3 D).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n),
      Real.log (q : ℝ) *
        ∑ r ∈ (Finset.Icc (D / q + 1) (n / q)).filter
            (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
          if q * r ∣ n - x then (moebius r : ℝ) else 0 := by
  have hnx_pos : 1 ≤ n - x := by omega
  have hnx_ne0 : n - x ≠ 0 := by omega
  have hcop_mx : Nat.Coprime (n - x) n := coprime_sub_of_coprime (by omega) hcop_xn
  set S_d := (n - x).divisors.filter (fun d => D < d ∧ Squarefree d)
  set Q := (Finset.Icc 3 D).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n)
  let R (q : ℕ) := (Finset.Icc (D / q + 1) (n / q)).filter
    (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n)
  have hlhs_rw :
      (∑ d ∈ S_d, ∑ q ∈ d.primeFactors.filter (fun q => q ≤ D),
        (moebius (d / q) : ℝ) * Real.log (q : ℝ)) =
      ∑ p ∈ S_d.sigma (fun d => d.primeFactors.filter (fun q => q ≤ D)),
        (moebius (p.1 / p.2) : ℝ) * Real.log (p.2 : ℝ) := by
    symm
    rw [Finset.sum_sigma]
  have hrhs_rw :
      (∑ q ∈ Q, Real.log (q : ℝ) * ∑ r ∈ R q, if q * r ∣ n - x then (moebius r : ℝ) else 0) =
      ∑ p ∈ Q.sigma (fun q => (R q).filter (fun r => q * r ∣ n - x)),
        Real.log (p.1 : ℝ) * (moebius p.2 : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hlhs_rw, hrhs_rw]
  refine Finset.sum_nbij'
    (fun p => ⟨p.2, p.1 / p.2⟩)
    (fun p => ⟨p.1 * p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, q⟩ hp
    simp only [S_d, Q, R, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
      Nat.mem_divisors, Nat.mem_primeFactors] at hp ⊢
    rcases hp with ⟨⟨⟨hdm, _⟩, hDd, hsq_d⟩, ⟨hqp, hqd, _⟩, hqD⟩
    have hmul : q * (d / q) = d := Nat.mul_div_cancel' hqd
    have hq_not_n : ¬ q ∣ n := by
      intro hqn
      have hq_mx : q ∣ n - x := hqd.trans hdm
      have hq_gcd : q ∣ Nat.gcd (n - x) n := Nat.dvd_gcd hq_mx hqn
      rw [hcop_mx] at hq_gcd
      exact hqp.not_dvd_one hq_gcd
    have hq_ge3 : 3 ≤ q := by
      have hq2 := hqp.two_le
      by_contra hlt3
      have hq_eq2 : q = 2 := by omega
      rcases he with ⟨k, hk⟩
      exact hq_not_n ⟨k, by rw [hq_eq2]; omega⟩
    have hr_gt : D / q + 1 ≤ d / q := by
      have hlt : D < (d / q) * q := by rw [mul_comm, hmul]; exact hDd
      have hdiv_lt : D / q < d / q := (Nat.div_lt_iff_lt_mul hqp.pos).mpr hlt
      omega
    have hr_le : d / q ≤ n / q := by
      have hd_le_mx : d ≤ n - x := Nat.le_of_dvd hnx_pos hdm
      have hmul_le : (d / q) * q ≤ n := by rw [mul_comm, hmul]; omega
      exact (Nat.le_div_iff_mul_le hqp.pos).mpr hmul_le
    have hsq_r : Squarefree (d / q) := squarefree_div_of_dvd hsq_d hqd
    have hcop_qr : Nat.Coprime q (d / q) := coprime_prime_div_of_squarefree hsq_d hqp hqd
    have hr_dvd_mx : (d / q) ∣ n - x := by
      have hr_d : (d / q) ∣ d := ⟨q, by rw [mul_comm, hmul]⟩
      exact hr_d.trans hdm
    have hcop_rn : Nat.Coprime (d / q) n := hcop_mx.coprime_dvd_left hr_dvd_mx
    have hqr_mx : q * (d / q) ∣ n - x := by rw [hmul]; exact hdm
    exact ⟨⟨⟨hq_ge3, hqD⟩, hqp, hq_not_n⟩, ⟨⟨hr_gt, hr_le⟩, hsq_r, hcop_qr, hcop_rn⟩, hqr_mx⟩
  · rintro ⟨q, r⟩ hp
    simp only [S_d, Q, R, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
      Nat.mem_divisors, Nat.mem_primeFactors] at hp ⊢
    rcases hp with ⟨⟨⟨hq3, hqD⟩, hqp, _⟩, ⟨⟨hr_lo, _⟩, hsq_r, hcop_qr, _⟩, hqr_mx⟩
    have hD_lt : D < q * r := by
      have hdiv_lt : D / q < r := by omega
      have hlt := (Nat.div_lt_iff_lt_mul hqp.pos).mp hdiv_lt
      rwa [mul_comm] at hlt
    have hsq_qr : Squarefree (q * r) :=
      (Nat.squarefree_mul hcop_qr).mpr ⟨hqp.squarefree, hsq_r⟩
    have hqr_ne0 : q * r ≠ 0 := by
      intro hz
      rw [hz] at hqr_mx
      exact hnx_ne0 (zero_dvd_iff.mp hqr_mx)
    exact ⟨⟨⟨hqr_mx, hnx_ne0⟩, hD_lt, hsq_qr⟩, ⟨hqp, dvd_mul_right q r, hqr_ne0⟩, hqD⟩
  · rintro ⟨d, q⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_primeFactors] at hp
    rw [Nat.mul_div_cancel' hp.2.1.2.1]
  · rintro ⟨q, r⟩ hp
    simp only [Q, Finset.mem_sigma, Finset.mem_filter] at hp
    rw [Nat.mul_div_right r hp.1.2.1.pos]
  · rintro ⟨d, q⟩ _
    exact mul_comm _ _

end AuxParityBuchstabAPSwap

open Finset ArithmeticFunction AuxParityBuchstabAPSwap in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hn he
  set D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  set X := (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n)
  set Q := (Finset.Icc 3 D).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n)
  let R (q : ℕ) := (Finset.Icc (D / q + 1) (n / q)).filter
    (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n)
  have hstep1 : ∀ x ∈ X,
      Real.log (x : ℝ) *
        (∑ d ∈ (n - x).divisors.filter (fun d => D < d ∧ Squarefree d),
          ∑ q ∈ d.primeFactors.filter (fun q => q ≤ D),
            (moebius (d / q) : ℝ) * Real.log (q : ℝ)) =
      ∑ q ∈ Q, Real.log (q : ℝ) *
        ∑ r ∈ R q, if q * r ∣ n - x then (moebius r : ℝ) * Real.log (x : ℝ) else 0 := by
    intro x hx
    simp only [X, Finset.mem_filter, Finset.mem_Icc] at hx
    rw [inner_divisor_eq_qr_sum he hx.1.2 (by omega) hx.2.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_assoc, mul_comm (Real.log (x : ℝ)) (Real.log (q : ℝ)), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  have h1 :
      (∑ x ∈ X, Real.log (x : ℝ) *
        (∑ d ∈ (n - x).divisors.filter (fun d => D < d ∧ Squarefree d),
          ∑ q ∈ d.primeFactors.filter (fun q => q ≤ D),
            (moebius (d / q) : ℝ) * Real.log (q : ℝ))) =
      ∑ x ∈ X, ∑ q ∈ Q, Real.log (q : ℝ) *
        ∑ r ∈ R q, if q * r ∣ n - x then (moebius r : ℝ) * Real.log (x : ℝ) else 0 := by
    exact Finset.sum_congr rfl hstep1
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hf :
      (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ q * r ∣ n - x) =
      X.filter (fun x => q * r ∣ n - x) := by
    ext x; simp only [X, Finset.mem_filter]; tauto
  rw [hf, ← Finset.sum_filter, ← Finset.mul_sum]
