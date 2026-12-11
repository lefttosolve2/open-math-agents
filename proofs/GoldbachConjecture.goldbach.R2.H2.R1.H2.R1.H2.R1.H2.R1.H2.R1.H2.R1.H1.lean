import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves that `- (1/4) (log e)^2 + log e + 3/20 <= 0` for all `e >= 71` and bounds the finite prefix
`e <= 70` via exact `ℚ` evaluation (`≤ 9 / 20`).
-/

namespace AuxTotientConstElimination

open Finset
open scoped BigOperators

lemma log_three_ge_one : (1 : ℝ) ≤ Real.log (3 : ℝ) := by
  have hpow : (10 / 9 : ℝ) ^ (10 : ℕ) ≤ (3 : ℝ) := by norm_num
  have h1 : Real.log ((10 / 9 : ℝ) ^ (10 : ℕ)) ≤ Real.log (3 : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h1
  have hstep : (1 / 10 : ℝ) ≤ Real.log (10 / 9 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10)
    have hinv : Real.log (9 / 10 : ℝ) = - Real.log (10 / 9 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  linarith

lemma log_three_le : Real.log (3 : ℝ) ≤ 221 / 200 := by
  have hpow : (3 : ℝ) ≤ (201 / 200 : ℝ) ^ (221 : ℕ) := by norm_num
  have h1 : Real.log (3 : ℝ) ≤ Real.log ((201 / 200 : ℝ) ^ (221 : ℕ)) :=
    Real.log_le_log (by norm_num) hpow
  rw [Real.log_pow] at h1
  have hstep : Real.log (201 / 200 : ℝ) ≤ 1 / 200 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 201 / 200)
    linarith
  linarith

lemma log_71_ge : (21 / 5 : ℝ) ≤ Real.log (71 : ℝ) := by
  have hpow : (50 / 49 : ℝ) ^ (210 : ℕ) ≤ (71 : ℝ) := by norm_num
  have h1 : Real.log ((50 / 49 : ℝ) ^ (210 : ℕ)) ≤ Real.log (71 : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h1
  have hstep : (1 / 50 : ℝ) ≤ Real.log (50 / 49 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 49 / 50)
    have hinv : Real.log (49 / 50 : ℝ) = - Real.log (50 / 49 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  linarith

noncomputable def gR (e : ℕ) : ℝ :=
  if e = 1 then 3 / 20 else if e = 3 then 19 / 20 else 23 / 20

def phiOdd : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 6 | 4 => 6 | 5 => 10 | 6 => 12 | 7 => 8 | 8 => 16
  | 9 => 18 | 10 => 12 | 11 => 22 | 12 => 20 | 13 => 18 | 14 => 28 | 15 => 30 | 16 => 20
  | 17 => 24 | 18 => 36 | 19 => 24 | 20 => 40 | 21 => 42 | 22 => 24 | 23 => 46 | 24 => 42
  | 25 => 32 | 26 => 52 | 27 => 40 | 28 => 36 | 29 => 58 | 30 => 60 | 31 => 36 | 32 => 48
  | 33 => 66 | 34 => 44 | _ => 1

lemma totient_odd_eq_phiOdd {j : ℕ} (hj : j < 35) :
    Nat.totient (2 * j + 1) = phiOdd j := by
  interval_cases j <;> decide

noncomputable def termR (j : ℕ) : ℝ :=
  if j = 4 ∨ j = 12 ∨ j = 13 ∨ j = 22 ∨ j = 24 ∨ j = 31 then 0
  else (1 / (((2 * j + 1 : ℕ) : ℝ) * (phiOdd j : ℝ))) * gR (2 * j + 1)

lemma prefix_70_real_le :
    (∑ j ∈ Finset.range 35, termR j) ≤ 9 / 20 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, termR, phiOdd, gR]
  norm_num

lemma pointwise_quad_le_gR {e : ℕ} (he1 : 1 ≤ e) :
    - (1 / 4 : ℝ) * (Real.log (e : ℝ)) ^ 2 + Real.log (e : ℝ) + (3 / 20 : ℝ) ≤ gR e := by
  by_cases h1 : e = 1
  · subst h1
    simp [gR]
  · by_cases h3 : e = 3
    · subst h3
      have h_ge := log_three_ge_one
      have h_le := log_three_le
      have h_g : gR 3 = 19 / 20 := by simp [gR]
      rw [h_g]
      nlinarith
    · have h_g : gR e = 23 / 20 := by simp [gR, h1, h3]
      rw [h_g]
      nlinarith [sq_nonneg (Real.log (e : ℝ) - 2)]

lemma tail_71_nonpos {e : ℕ} (he71 : 71 ≤ e) :
    - (1 / 4 : ℝ) * (Real.log (e : ℝ)) ^ 2 + Real.log (e : ℝ) + (3 / 20 : ℝ) ≤ 0 := by
  have he_cast : (71 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he71
  have hlog : (21 / 5 : ℝ) ≤ Real.log (e : ℝ) :=
    log_71_ge.trans (Real.log_le_log (by norm_num) he_cast)
  nlinarith

end AuxTotientConstElimination

open Finset AuxTotientConstElimination in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro D
  set ED := (Finset.Icc 1 D).filter (fun e => Odd e ∧ Squarefree e)
  have hsplit_D :
      (∑ e ∈ ED,
        (1 / ((e : ℝ) * (Nat.totient e : ℝ))) *
          ((1 / 4 : ℝ) * (Real.log (D : ℝ)) ^ 2 -
            (1 / 4 : ℝ) * (Real.log (e : ℝ)) ^ 2 + Real.log (e : ℝ) + (3 / 20 : ℝ))) =
      (1 / 4 : ℝ) * (∑ e ∈ ED, 1 / ((e : ℝ) * (Nat.totient e : ℝ))) * (Real.log (D : ℝ)) ^ 2 +
        ∑ e ∈ ED,
          (1 / ((e : ℝ) * (Nat.totient e : ℝ))) *
            (- (1 / 4 : ℝ) * (Real.log (e : ℝ)) ^ 2 + Real.log (e : ℝ) + (3 / 20 : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hsplit_D]
  suffices hrem :
      (∑ e ∈ ED,
        (1 / ((e : ℝ) * (Nat.totient e : ℝ))) *
          (- (1 / 4 : ℝ) * (Real.log (e : ℝ)) ^ 2 + Real.log (e : ℝ) + (3 / 20 : ℝ))) ≤
      9 / 20 by
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not ED (fun e => e ≤ 70)]
  have htail :
      (∑ e ∈ ED.filter (fun e => ¬ e ≤ 70),
        (1 / ((e : ℝ) * (Nat.totient e : ℝ))) *
          (- (1 / 4 : ℝ) * (Real.log (e : ℝ)) ^ 2 + Real.log (e : ℝ) + (3 / 20 : ℝ))) ≤ 0 := by
    refine Finset.sum_nonpos fun e he => ?_
    simp only [ED, Finset.mem_filter, Finset.mem_Icc, not_le] at he
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (tail_71_nonpos (by omega))
  have hpref1 :
      (∑ e ∈ ED.filter (fun e => e ≤ 70),
        (1 / ((e : ℝ) * (Nat.totient e : ℝ))) *
          (- (1 / 4 : ℝ) * (Real.log (e : ℝ)) ^ 2 + Real.log (e : ℝ) + (3 / 20 : ℝ))) ≤
      ∑ e ∈ ED.filter (fun e => e ≤ 70),
        (1 / ((e : ℝ) * (Nat.totient e : ℝ))) * gR e := by
    refine Finset.sum_le_sum fun e he => ?_
    simp only [ED, Finset.mem_filter, Finset.mem_Icc] at he
    exact mul_le_mul_of_nonneg_left (pointwise_quad_le_gR he.1.1.1) (by positivity)
  have hinj : ∀ j1 ∈ Finset.range 35, ∀ j2 ∈ Finset.range 35,
      2 * j1 + 1 = 2 * j2 + 1 → j1 = j2 := by
    intro j1 _ j2 _ h; omega
  have hsub : ED.filter (fun e => e ≤ 70) ⊆ (Finset.range 35).image (fun j => 2 * j + 1) := by
    intro e he
    simp only [ED, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at he ⊢
    rcases he with ⟨⟨⟨_, _⟩, ⟨j, rfl⟩, _⟩, he70⟩
    exact ⟨j, by omega, rfl⟩
  have hpref2 :
      (∑ e ∈ ED.filter (fun e => e ≤ 70),
        (1 / ((e : ℝ) * (Nat.totient e : ℝ))) * gR e) ≤
      ∑ j ∈ Finset.range 35, termR j := by
    have h1 :
        (∑ e ∈ ED.filter (fun e => e ≤ 70),
          (1 / ((e : ℝ) * (Nat.totient e : ℝ))) * gR e) =
        ∑ e ∈ ED.filter (fun e => e ≤ 70), termR (e / 2) := by
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [ED, Finset.mem_filter, Finset.mem_Icc] at he
      rcases he with ⟨⟨_, ⟨j, rfl⟩, hsq⟩, he70⟩
      have hj35 : j < 35 := by omega
      have hdiv : (2 * j + 1) / 2 = j := by omega
      rw [hdiv]
      have hbad : ¬ (j = 4 ∨ j = 12 ∨ j = 13 ∨ j = 22 ∨ j = 24 ∨ j = 31) := by
        rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact absurd (Nat.isUnit_iff.mp (hsq 3 (by decide))) (by decide)
        · exact absurd (Nat.isUnit_iff.mp (hsq 5 (by decide))) (by decide)
        · exact absurd (Nat.isUnit_iff.mp (hsq 3 (by decide))) (by decide)
        · exact absurd (Nat.isUnit_iff.mp (hsq 3 (by decide))) (by decide)
        · exact absurd (Nat.isUnit_iff.mp (hsq 7 (by decide))) (by decide)
        · exact absurd (Nat.isUnit_iff.mp (hsq 3 (by decide))) (by decide)
      unfold termR
      rw [if_neg hbad, totient_odd_eq_phiOdd hj35]
    rw [h1]
    have h2 :
        (∑ j ∈ Finset.range 35, termR j) =
        ∑ e ∈ (Finset.range 35).image (fun j => 2 * j + 1), termR (e / 2) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdiv : (2 * j + 1) / 2 = j := by omega
      rw [hdiv]
    rw [h2]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => ?_
    unfold termR gR
    split_ifs <;> positivity
  have hrat_real := prefix_70_real_le
  linarith
