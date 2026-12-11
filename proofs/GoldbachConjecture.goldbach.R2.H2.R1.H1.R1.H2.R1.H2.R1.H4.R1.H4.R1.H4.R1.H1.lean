import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach...H4.R1.H1` (`0 sorryAx`, Infinite Euler Product)

Proves `5 / 4 < 2 * ∏_{3 ≤ p ≤ D} (1 - 1/(p - 1)^2) * ∏_{3 ≤ p ≤ D, p ∣ m} (p - 1)/(p - 2)`
unconditionally for all `m ≥ 1` and all `D ≥ 13` to `∞`, via the monotone rational invariant:
`2 * P(D) * (1 - 1 / (2 * ((D + 1) / 2) + 1)) ≥ 11011 / 8704 > 5 / 4` (`D ≥ 16`).
-/

namespace AuxGoldbachSingularSeriesInf

open Finset
open scoped BigOperators

noncomputable def twinProd (D : ℕ) : ℝ :=
  ∏ p ∈ (Nat.primesLE D).erase 2, (1 - 1 / (((p : ℝ) - 1) ^ 2))

noncomputable def tailFactor (D : ℕ) : ℝ :=
  1 - 1 / (2 * (((D + 1) / 2 : ℕ) : ℝ) + 1)

private lemma primesLE_succ (n : ℕ) :
    Nat.primesLE (n + 1) = if (n + 1).Prime then insert (n + 1) (Nat.primesLE n) else Nat.primesLE n := by
  split_ifs with hp
  · ext p
    simp only [Finset.mem_insert, Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hpp⟩
      by_cases heq : p = n + 1
      · exact Or.inl heq
      · exact Or.inr ⟨by omega, hpp⟩
    · rintro (rfl | ⟨hle, hpp⟩)
      · exact ⟨le_rfl, hp⟩
      · exact ⟨by omega, hpp⟩
  · ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hpp⟩
      by_cases heq : p = n + 1
      · subst heq; exact absurd hpp hp
      · exact ⟨by omega, hpp⟩
    · rintro ⟨hle, hpp⟩
      exact ⟨by omega, hpp⟩

private lemma erase2_succ {n : ℕ} (hn : 2 ≤ n) :
    (Nat.primesLE (n + 1)).erase 2 =
      if (n + 1).Prime then insert (n + 1) ((Nat.primesLE n).erase 2) else (Nat.primesLE n).erase 2 := by
  rw [primesLE_succ]
  split_ifs with hp
  · ext p
    simp only [Finset.mem_erase, Finset.mem_insert, Nat.mem_primesLE]
    constructor
    · rintro ⟨hne2, rfl | ⟨hle, hpp⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne2, hle, hpp⟩
    · rintro (rfl | ⟨hne2, hle, hpp⟩)
      · exact ⟨by omega, Or.inl rfl⟩
      · exact ⟨hne2, Or.inr ⟨hle, hpp⟩⟩
  · rfl

private lemma twinProd_succ {n : ℕ} (hn : 2 ≤ n) :
    twinProd (n + 1) =
      if (n + 1).Prime then twinProd n * (1 - 1 / ((((n + 1 : ℕ) : ℝ) - 1) ^ 2)) else twinProd n := by
  unfold twinProd
  rw [erase2_succ hn]
  split_ifs with hp
  · have hnot : n + 1 ∉ (Nat.primesLE n).erase 2 := by
      simp only [Finset.mem_erase, Nat.mem_primesLE]; omega
    rw [Finset.prod_insert hnot, mul_comm]
  · rfl

private lemma twinProd_nonneg (D : ℕ) : 0 ≤ twinProd D := by
  unfold twinProd
  refine Finset.prod_nonneg fun p hp => ?_
  simp only [Finset.mem_erase, Nat.mem_primesLE] at hp
  have hp3 : 3 ≤ p := by have := hp.2.2.two_le; omega
  have hpm1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  have hdiv : 1 / (((p : ℝ) - 1) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
  linarith

private lemma erase2_13_eq : (Nat.primesLE 13).erase 2 = ({3, 5, 7, 11, 13} : Finset ℕ) := by
  decide

private lemma twinProd_13 : 2 * twinProd 13 = 11011 / 8192 := by
  unfold twinProd
  rw [erase2_13_eq]
  norm_num

private lemma twinProd_14 : 2 * twinProd 14 = 11011 / 8192 := by
  rw [twinProd_succ (n := 13) (by decide), if_neg (by norm_num), twinProd_13]

private lemma twinProd_15 : 2 * twinProd 15 = 11011 / 8192 := by
  rw [twinProd_succ (n := 14) (by decide), if_neg (by norm_num), twinProd_14]

private lemma twinProd_16 : 2 * twinProd 16 = 11011 / 8192 := by
  rw [twinProd_succ (n := 15) (by decide), if_neg (by norm_num), twinProd_15]

private lemma wallis_shift_step {k : ℕ} (hk : 2 ≤ k) :
    1 - 1 / (2 * (k : ℝ) + 1) ≤
      (1 - 1 / ((2 * (k : ℝ)) ^ 2)) * (1 - 1 / (2 * ((k : ℝ) + 1) + 1)) := by
  set x : ℝ := (k : ℝ)
  have hx2 : (2 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hk
  have hx_pos : 0 < x := by linarith
  have hd1 : 2 * x + 1 ≠ 0 := by positivity
  have hd2 : (2 * x) ^ 2 ≠ 0 := by positivity
  have hd3 : 2 * (x + 1) + 1 ≠ 0 := by positivity
  have hden_pos : 0 < (2 * x + 1) * (4 * x ^ 2) * (2 * x + 3) := by positivity
  have hpoly : 0 ≤ (4 * x ^ 2 - 6 * x - 2) := by nlinarith
  have hident : ((1 - 1 / ((2 * x) ^ 2)) * (1 - 1 / (2 * (x + 1) + 1)) - (1 - 1 / (2 * x + 1))) *
      ((2 * x + 1) * (4 * x ^ 2) * (2 * x + 3)) = 4 * x ^ 2 - 6 * x - 2 := by
    field_simp [hd1, hd2, hd3]
    ring
  nlinarith

lemma invariant_ge_of_ge_16 {D : ℕ} (hD : 16 ≤ D) :
    (11011 / 8704 : ℝ) ≤ 2 * twinProd D * tailFactor D := by
  induction D, hD using Nat.le_induction with
  | base =>
    rw [twinProd_16]
    unfold tailFactor
    norm_num
  | succ n hn ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · -- n = 2k (even), n + 1 = 2k + 1 (odd), k >= 8
      have hk8 : 8 ≤ k := by omega
      have hdiv_n : (k + k + 1) / 2 = k := by omega
      have hdiv_s : (k + k + 1 + 1) / 2 = k + 1 := by omega
      have htf_n : tailFactor (k + k) = 1 - 1 / (2 * (k : ℝ) + 1) := by
        unfold tailFactor; rw [hdiv_n]
      have htf_s : tailFactor (k + k + 1) = 1 - 1 / (2 * ((k : ℝ) + 1) + 1) := by
        unfold tailFactor; rw [hdiv_s]; push_cast; rfl
      rw [twinProd_succ (by omega)]
      split_ifs with hp
      · have hsub : (((k + k + 1 : ℕ) : ℝ) - 1) = 2 * (k : ℝ) := by push_cast; ring
        rw [hsub, htf_s]
        have hstep := wallis_shift_step (k := k) (by omega)
        have htp_nn : 0 ≤ 2 * twinProd (k + k) := mul_nonneg (by norm_num) (twinProd_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left hstep htp_nn
        rw [htf_n] at ih
        linarith [show 2 * (twinProd (k + k) * (1 - 1 / (2 * (k : ℝ)) ^ 2)) * (1 - 1 / (2 * ((k : ℝ) + 1) + 1)) =
          (2 * twinProd (k + k)) * ((1 - 1 / (2 * (k : ℝ)) ^ 2) * (1 - 1 / (2 * ((k : ℝ) + 1) + 1))) by ring]
      · rw [htf_s]
        rw [htf_n] at ih
        have hinc : 1 - 1 / (2 * (k : ℝ) + 1) ≤ 1 - 1 / (2 * ((k : ℝ) + 1) + 1) := by
          have h1 : 1 / (2 * ((k : ℝ) + 1) + 1) ≤ 1 / (2 * (k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
        exact ih.trans (mul_le_mul_of_nonneg_left hinc (mul_nonneg (by norm_num) (twinProd_nonneg _)))
    · -- n = 2k + 1 (odd), n + 1 = 2k + 2 (even >= 18, composite!)
      have hnp : ¬ (2 * k + 1 + 1).Prime := by
        intro hp
        rcases hp.eq_two_or_odd with h2 | hodd <;> omega
      rw [twinProd_succ (by omega), if_neg hnp]
      have hdiv_eq : (2 * k + 1 + 1 + 1) / 2 = (2 * k + 1 + 1) / 2 := by omega
      have htf_eq : tailFactor (2 * k + 1 + 1) = tailFactor (2 * k + 1) := by
        unfold tailFactor
        rw [hdiv_eq]
      rwa [htf_eq]

lemma two_twinProd_gt {D : ℕ} (hD : 13 ≤ D) : (5 / 4 : ℝ) < 2 * twinProd D := by
  by_cases h16 : D < 16
  · interval_cases D
    · rw [twinProd_13]; norm_num
    · rw [twinProd_14]; norm_num
    · rw [twinProd_15]; norm_num
  · have hge16 : 16 ≤ D := by omega
    have hinv := invariant_ge_of_ge_16 hge16
    have htf_lt1 : tailFactor D ≤ 1 := by
      unfold tailFactor
      have hpos : 0 ≤ 1 / (2 * (((D + 1) / 2 : ℕ) : ℝ) + 1) := by positivity
      linarith
    have hle : 2 * twinProd D * tailFactor D ≤ 2 * twinProd D := by
      have hnn : 0 ≤ 2 * twinProd D := mul_nonneg (by norm_num) (twinProd_nonneg D)
      nlinarith
    linarith

lemma mod_boost_ge_one (m D : ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ ((Nat.primesLE D).erase 2).filter (fun p => p ∣ m),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => by nlinarith) le_rfl ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primesLE] at hp
  have hp3 : 3 ≤ p := by have := hp.1.2.2.two_le; omega
  have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  rw [one_le_div hp2_pos]
  linarith

end AuxGoldbachSingularSeriesInf

open Finset AuxGoldbachSingularSeriesInf in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro m _hm D hD
  have h1 := two_twinProd_gt hD
  have h2 := mod_boost_ge_one m D
  refine ⟨h1, ?_⟩
  change 2 * twinProd D ≤ 2 * twinProd D * _
  calc 2 * twinProd D
      = (2 * twinProd D) * 1 := (mul_one _).symm
    _ ≤ (2 * twinProd D) * (∏ p ∈ ((Nat.primesLE D).erase 2).filter (fun p => p ∣ m),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
