import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R3
-- Credit: @perturbedmuffin
-- Weighted Cauchy condensation: on the block from 2^n to 2^(n+1) each term j^eps a_j is at most
-- (2^(n+1))^eps a_(2^n), so the block is at most 2^eps 2^((1+eps) n) a_(2^n); the sums up to 2^n are
-- then bounded by the first term plus 2^eps times the condensed series.

namespace WeightedCondensation

/-- One dyadic block. -/
theorem block (a : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (ha0 : ∀ j, 0 ≤ a j) (hanti : Antitone a) (n : ℕ) :
    ∑ i ∈ (Finset.Ico (2 ^ n) (2 ^ (n + 1)) : Finset ℕ), (i : ℝ) ^ ε * a i
      ≤ (2 : ℝ) ^ ε * ((2 : ℝ) ^ ((1 + ε) * (n : ℝ)) * a (2 ^ n)) := by
  have hcard : (Finset.Ico (2 ^ n) (2 ^ (n + 1)) : Finset ℕ).card = 2 ^ n := by
    rw [Nat.card_Ico, pow_succ]
    omega
  have key : (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1)) ^ ε
      = (2 : ℝ) ^ ε * (2 : ℝ) ^ ((1 + ε) * (n : ℝ)) := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_natCast 2 (n + 1),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  calc ∑ i ∈ (Finset.Ico (2 ^ n) (2 ^ (n + 1)) : Finset ℕ), (i : ℝ) ^ ε * a i
      ≤ ∑ _i ∈ (Finset.Ico (2 ^ n) (2 ^ (n + 1)) : Finset ℕ), ((2 : ℝ) ^ (n + 1)) ^ ε * a (2 ^ n) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
        have g1 : (i : ℝ) ^ ε ≤ ((2 : ℝ) ^ (n + 1)) ^ ε := by
          apply Real.rpow_le_rpow (Nat.cast_nonneg i) _ hε
          exact_mod_cast hi2.le
        have g2 : a i ≤ a (2 ^ n) := hanti hi1
        exact mul_le_mul g1 g2 (ha0 _) (Real.rpow_nonneg (by positivity) ε)
    _ = (2 : ℝ) ^ n * (((2 : ℝ) ^ (n + 1)) ^ ε * a (2 ^ n)) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = (2 : ℝ) ^ ε * ((2 : ℝ) ^ ((1 + ε) * (n : ℝ)) * a (2 ^ n)) := by
        rw [← mul_assoc, key, mul_assoc]

theorem condense (a : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (ha0 : ∀ j, 0 ≤ a j) (hanti : Antitone a)
    (hs : Summable (fun m : ℕ => (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m))) :
    Summable (fun j : ℕ => (j : ℝ) ^ ε * a j) := by
  have hb0 : ∀ j : ℕ, 0 ≤ (j : ℝ) ^ ε * a j := fun j =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j) ε) (ha0 j)
  have hc0 : ∀ m : ℕ, 0 ≤ (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m) := fun m =>
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (ha0 _)
  have h2ε : (0 : ℝ) ≤ (2 : ℝ) ^ ε := Real.rpow_nonneg (by norm_num) ε
  have hdy : ∀ n : ℕ, ∑ i ∈ Finset.range (2 ^ n), (i : ℝ) ^ ε * a i
      ≤ ((0 : ℕ) : ℝ) ^ ε * a 0
        + (2 : ℝ) ^ ε * ∑ m ∈ Finset.range n, (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)),
        Finset.sum_range_succ, mul_add]
      have hb := block a ε hε ha0 hanti n
      linarith
  refine summable_of_sum_range_le (c := ((0 : ℕ) : ℝ) ^ ε * a 0
      + (2 : ℝ) ^ ε * ∑' m : ℕ, (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m)) hb0 ?_
  intro n
  have h1 : ∑ i ∈ Finset.range n, (i : ℝ) ^ ε * a i
      ≤ ∑ i ∈ Finset.range (2 ^ n), (i : ℝ) ^ ε * a i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (Nat.lt_two_pow_self).le) (fun i _ _ => hb0 i)
  have h2 : ∑ m ∈ Finset.range n, (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m)
      ≤ ∑' m : ℕ, (2 : ℝ) ^ ((1 + ε) * (m : ℝ)) * a (2 ^ m) :=
    hs.sum_le_tsum (Finset.range n) (fun i _ => hc0 i)
  have h3 := mul_le_mul_of_nonneg_left h2 h2ε
  linarith [hdy n]

end WeightedCondensation

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3.H1 := by
  intro a ε hε ha0 hanti hs
  exact WeightedCondensation.condense a ε hε ha0 hanti hs
