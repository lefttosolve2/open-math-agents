import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach.R2.H3.R1.H1` (`0 sorryAx`, Buchstab–Vaughan Identity)

Proves reciprocal-divisor inversion on the long-divisor tail `d > D`, eliminates non-squarefree
moduli, and establishes `(μ d : ℝ) * log d = - ∑_{q ∈ d.primeFactors} (μ (d / q) : ℝ) * log q`.
-/

namespace AuxGoldbachParityBuchstab

open Finset ArithmeticFunction
open scoped BigOperators

lemma coprime_sub_of_coprime {x n : ℕ} (hx : x ≤ n) (hcop : Nat.Coprime x n) :
    Nat.Coprime (n - x) n := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  have h1 : Nat.gcd (n - x) n ∣ x := by
    have hd1 : Nat.gcd (n - x) n ∣ n - x := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (n - x) n ∣ n := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (n - x) n ∣ n - (n - x) := Nat.dvd_sub hd2 hd1
    rwa [Nat.sub_sub_self hx] at hd3
  have h2 : Nat.gcd (n - x) n ∣ Nat.gcd x n := Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _)
  rw [hcop] at h2
  exact Nat.dvd_one.mp h2

lemma moebius_mul_log_eq_neg_sum_primeFactors {d : ℕ} (hd : Squarefree d) :
    (moebius d : ℝ) * Real.log (d : ℝ) =
      - ∑ q ∈ d.primeFactors, (moebius (d / q) : ℝ) * Real.log (q : ℝ) := by
  have hprod : ∏ q ∈ d.primeFactors, q = d := Nat.prod_primeFactors_of_squarefree hd
  have hpos : ∀ q ∈ d.primeFactors, (0 : ℝ) < (q : ℝ) := fun q hq =>
    by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
  have hlog : Real.log (d : ℝ) = ∑ q ∈ d.primeFactors, Real.log (q : ℝ) := by
    conv_lhs => rw [← hprod, Nat.cast_prod]
    exact Real.log_prod fun q hq => (hpos q hq).ne'
  rw [hlog, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
  have hmul : q * (d / q) = d := Nat.mul_div_cancel' hqdvd
  have hndvd : ¬ q ∣ (d / q) := by
    intro h2
    obtain ⟨c, hc⟩ := h2
    have hsq_dvd : q * q ∣ d := ⟨c, by rw [← hmul, hc]; ring⟩
    exact hqp.ne_one (Nat.isUnit_iff.mp (hd q hsq_dvd))
  have hcop : Nat.Coprime q (d / q) := hqp.coprime_iff_not_dvd.mpr hndvd
  have hmu : moebius d = - moebius (d / q) := by
    conv_lhs => rw [← hmul]
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hqp]
    ring
  rw [hmu]
  push_cast
  ring

lemma long_divisor_inversion (n D : ℕ) (hn : 4 ≤ n) :
    (∑ k ∈ (Finset.Icc 1 ((n - 1) / (D + 1))).filter (fun k => Nat.Coprime k n),
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter
          (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧ x + k * D < n),
        Real.log (x : ℝ) * (moebius ((n - x) / k) : ℝ) * Real.log (((n - x) / k : ℕ) : ℝ)) =
    ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
      Real.log (x : ℝ) *
        ∑ d ∈ (n - x).divisors.filter (fun d => D < d),
          (moebius d : ℝ) * Real.log (d : ℝ) := by
  have hcomm :
      (∑ k ∈ (Finset.Icc 1 ((n - 1) / (D + 1))).filter (fun k => Nat.Coprime k n),
        ∑ x ∈ (Finset.Icc 1 (n - 2)).filter
            (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧ x + k * D < n),
          Real.log (x : ℝ) * (moebius ((n - x) / k) : ℝ) * Real.log (((n - x) / k : ℕ) : ℝ)) =
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
        ∑ k ∈ (Finset.Icc 1 ((n - 1) / (D + 1))).filter (fun k => Nat.Coprime k n),
          if k ∣ (n - x) ∧ x + k * D < n then
            Real.log (x : ℝ) * (moebius ((n - x) / k) : ℝ) * Real.log (((n - x) / k : ℕ) : ℝ)
          else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    tauto
  rw [hcomm]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx
  have hpos : 0 < n - x := by omega
  have hcop : Nat.Coprime (n - x) n := coprime_sub_of_coprime (by omega) hx.2.2
  rw [Finset.mul_sum, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun d => (n - x) / d) (fun k => (n - x) / k) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
    obtain ⟨⟨hdvd, _⟩, hdgt⟩ := hd
    have hdpos : 0 < d := by omega
    have hk_mul : (n - x) / d * d = n - x := Nat.div_mul_cancel hdvd
    have hk_dvd : (n - x) / d ∣ n - x := ⟨d, hk_mul.symm⟩
    have hk_pos : 1 ≤ (n - x) / d := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hdpos
    have hk_le : (n - x) / d ≤ (n - 1) / (D + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < D + 1)]
      have h1 : (n - x) / d * (D + 1) ≤ (n - x) / d * d :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hdgt)
      omega
    have hk_lt : x + (n - x) / d * D < n := by
      have h1 : (n - x) / d * D < (n - x) / d * d :=
        Nat.mul_lt_mul_of_pos_left hdgt (by omega)
      omega
    exact ⟨⟨⟨hk_pos, hk_le⟩, hcop.coprime_dvd_left hk_dvd⟩, hk_dvd, hk_lt⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hk ⊢
    obtain ⟨⟨⟨hkpos, _⟩, _⟩, hkdvd, hklt⟩ := hk
    have hd_mul : k * ((n - x) / k) = n - x := Nat.mul_div_cancel' hkdvd
    have hd_dvd : (n - x) / k ∣ n - x := ⟨k, by rw [mul_comm, hd_mul]⟩
    have hd_gt : D < (n - x) / k := by
      by_contra hle
      push_neg at hle
      have h1 : k * ((n - x) / k) ≤ k * D := Nat.mul_le_mul_left k hle
      omega
    exact ⟨⟨hd_dvd, hpos.ne'⟩, hd_gt⟩
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hpos.ne'
  · intro k hk
    simp only [Finset.mem_filter] at hk
    exact Nat.div_div_self hk.2.1 hpos.ne'
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Nat.div_div_self hd.1.1 hpos.ne']
    ring

end AuxGoldbachParityBuchstab

open Finset ArithmeticFunction AuxGoldbachParityBuchstab in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H3_R1.H1 := by
  intro n D hn
  rw [long_divisor_inversion n D hn, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsq_only :
      (∑ d ∈ (n - x).divisors.filter (fun d => D < d), (moebius d : ℝ) * Real.log (d : ℝ)) =
      ∑ d ∈ (n - x).divisors.filter (fun d => D < d ∧ Squarefree d),
        (moebius d : ℝ) * Real.log (d : ℝ) := by
    have hf : (n - x).divisors.filter (fun d => D < d ∧ Squarefree d) =
        ((n - x).divisors.filter (fun d => D < d)).filter Squarefree := by
      ext d; simp only [Finset.mem_filter, and_assoc]
    rw [hf, Finset.sum_filter (s := (n - x).divisors.filter (fun d => D < d))]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hsq
    · rfl
    · simp [moebius_eq_zero_of_not_squarefree hsq]
  rw [hsq_only]
  have hbuch :
      (∑ d ∈ (n - x).divisors.filter (fun d => D < d ∧ Squarefree d),
        (moebius d : ℝ) * Real.log (d : ℝ)) =
      - ∑ d ∈ (n - x).divisors.filter (fun d => D < d ∧ Squarefree d),
          ∑ q ∈ d.primeFactors, (moebius (d / q) : ℝ) * Real.log (q : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    exact moebius_mul_log_eq_neg_sum_primeFactors hd.2.2
  rw [hbuch]
  ring
