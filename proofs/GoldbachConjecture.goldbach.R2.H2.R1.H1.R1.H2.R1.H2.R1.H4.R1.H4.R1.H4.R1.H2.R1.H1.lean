import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach...H4.R1.H2.R1.H1` (`0 sorryAx`)

Consolidates `odd_sum D - even_sum D` into `-∑_{1 ≤ d ≤ D, Odd d, Coprime d m} μ(d) (log d / φ(d))`
via `ArithmeticFunction.moebius_apply_of_squarefree` and `moebius_eq_zero_of_not_squarefree`.
-/

namespace AuxGoldbachMoebiusLandau

open Finset ArithmeticFunction
open scoped BigOperators

lemma coprime_two_mul_iff (d m : ℕ) :
    Nat.Coprime d (2 * m) ↔ Odd d ∧ Nat.Coprime d m := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd,
    Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h2, hm⟩; exact ⟨by omega, hm⟩
  · rintro ⟨h2, hm⟩; exact ⟨by omega, hm⟩

lemma neg_moebius_eq_parity (d : ℕ) (f : ℝ) :
    (if Squarefree d ∧ cardFactors d % 2 = 1 then f else 0) -
      (if Squarefree d ∧ cardFactors d % 2 = 0 then f else 0) =
      -(moebius d : ℝ) * f := by
  by_cases hsq : Squarefree d
  · rw [moebius_apply_of_squarefree hsq]
    rcases Nat.mod_two_eq_zero_or_one (cardFactors d) with h0 | h1
    · simp only [hsq, h0, one_ne_zero, and_false, and_self, ↓reduceIte, zero_sub]
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [hc, pow_mul]
      norm_num
    · simp only [hsq, h1, one_ne_zero, and_false, and_self, ↓reduceIte, sub_zero]
      have hk : cardFactors d = 2 * (cardFactors d / 2) + 1 := by omega
      rw [hk, pow_add, pow_mul]
      norm_num
  · rw [moebius_eq_zero_of_not_squarefree hsq]
    simp [hsq]

end AuxGoldbachMoebiusLandau

open Finset ArithmeticFunction AuxGoldbachMoebiusLandau in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro m D _hm hD
  set S2 := (Finset.Icc 2 D).filter (fun d => Nat.Coprime d (2 * m))
  have hf1 : (Finset.Icc 2 D).filter
      (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ cardFactors d % 2 = 1) =
      S2.filter (fun d => Squarefree d ∧ cardFactors d % 2 = 1) := by
    ext d; simp only [S2, Finset.mem_filter, and_assoc]
  have hf0 : (Finset.Icc 2 D).filter
      (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ cardFactors d % 2 = 0) =
      S2.filter (fun d => Squarefree d ∧ cardFactors d % 2 = 0) := by
    ext d; simp only [S2, Finset.mem_filter, and_assoc]
  rw [hf1, hf0, Finset.sum_filter (s := S2), Finset.sum_filter (s := S2), ← Finset.sum_sub_distrib]
  have hsum2 : (∑ d ∈ S2,
      ((if Squarefree d ∧ cardFactors d % 2 = 1 then Real.log (d : ℝ) / (Nat.totient d : ℝ) else 0) -
       (if Squarefree d ∧ cardFactors d % 2 = 0 then Real.log (d : ℝ) / (Nat.totient d : ℝ) else 0))) =
      ∑ d ∈ S2, -(moebius d : ℝ) * (Real.log (d : ℝ) / (Nat.totient d : ℝ)) :=
    Finset.sum_congr rfl fun d _ => neg_moebius_eq_parity d _
  rw [hsum2]
  have hS_eq : S2 = (Finset.Icc 2 D).filter (fun d => Odd d ∧ Nat.Coprime d m) := by
    ext d
    simp only [S2, Finset.mem_filter, coprime_two_mul_iff]
  rw [hS_eq]
  have hIcc : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.filter_insert]
  have h1_cond : Odd 1 ∧ Nat.Coprime 1 m := ⟨odd_one, Nat.coprime_one_left m⟩
  rw [if_pos h1_cond, Finset.sum_insert (by simp)]
  simp only [Nat.cast_one, Real.log_one, zero_div, mul_zero, zero_add]
  simp_rw [neg_mul]
  rw [Finset.sum_neg_distrib]
