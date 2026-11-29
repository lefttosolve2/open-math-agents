import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mo-315770.R1.H2.R1.H2.R1.H2.R1 of step mo-315770.R1.H2.R1.H2.R1.H2 (MathOverflow 315770, the even remainder of reduction
-- mo-315770.R1.H2.R1.H2.R1). Each H becomes its own step once this file is accepted.
--
-- What main proves outright: the step for n = 2 a b^k, 2 a^k b with odd primes a < b and k >= 3.
-- Method: the divisor sum is S_k = sum over i <= k and the divisors e of n / R^k of 1 / (R^i e + 1). For k >= K it lies
-- between S_K and S_K + sum_e 1 / (2 R^K e) (geometric tail, R >= 3); both bounds are antitone in each prime, and a case
-- tree over the primes (exact thresholds by rational arithmetic, rechecked by norm_num) puts S_k strictly between two
-- consecutive integers. Where the bounds straddle an integer the branch treats k = K exactly and continues with K + 1.
--
-- What is left (the hypotheses of the step, minus the families above), split by the number of distinct primes:
--   H1: exactly three distinct primes.   H2: at least four distinct primes.
--
-- Tested: the step has no counterexample for 1 <= n < 6*10^10 (float search, near hits checked exactly).
-- H1 and H2 are sub-cases of the step, so they are tested on the same range.
--
-- Source: Z.-W. Sun, MathOverflow 315770, conjecture (i); open.

namespace OMA315770kD

theorem geo (x r : ℚ) (hx : 0 < x) (hr : 3 ≤ r) (K k : ℕ) (h : K ≤ k) :
    (∑ i ∈ Finset.range (k + 1), 1 / (r ^ i * x + 1)) + 1 / (2 * r ^ k * x) ≤
    (∑ i ∈ Finset.range (K + 1), 1 / (r ^ i * x + 1)) + 1 / (2 * r ^ K * x) := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    rw [Finset.sum_range_succ]
    have hy : 0 < r ^ k * x := by positivity
    have e1 : 1 / (r ^ (k + 1) * x + 1) ≤ 1 / (r * (r ^ k * x)) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_succ]; nlinarith
    have e2 : 1 / (r * (r ^ k * x)) + 1 / (2 * r ^ (k + 1) * x) ≤ 1 / (2 * r ^ k * x) := by
      have hr0 : r ≠ 0 := by linarith
      have hrk : r ^ k ≠ 0 := by positivity
      have hx0 : x ≠ 0 := hx.ne'
      rw [show 1 / (r * (r ^ k * x)) + 1 / (2 * r ^ (k + 1) * x) = 3 / r * (1 / (2 * r ^ k * x)) by
        rw [pow_succ]; field_simp; ring]
      have h3 : 3 / r ≤ 1 := by rw [div_le_one (by linarith)]; exact hr
      have h0 : 0 ≤ 1 / (2 * r ^ k * x) := by positivity
      nlinarith
    linarith

theorem tail (a b : ℕ) (oa : 1 ≤ a) (ob : 1 ≤ b) (hR : 3 ≤ b) (K k : ℕ) (h : K ≤ k) :
    (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (a : ℚ)) + 1))) < ((∑ i ∈ Finset.range (K + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (a : ℚ)) + 1))) + (1 / (2 * (b : ℚ) ^ K * (1)) + 1 / (2 * (b : ℚ) ^ K * ((a : ℚ))) + 1 / (2 * (b : ℚ) ^ K * (2)) + 1 / (2 * (b : ℚ) ^ K * (2 * (a : ℚ))))) := by
  have hr : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hR
  have pa : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have pb : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  simp only [Finset.sum_add_distrib]
  have g0 := geo (1) (b : ℚ) one_pos hr K k h
  have g1 := geo ((a : ℚ)) (b : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have g2 := geo (2) (b : ℚ) (by norm_num) hr K k h
  have g3 := geo (2 * (a : ℚ)) (b : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have hp1 : (0 : ℚ) < 1 / (2 * (b : ℚ) ^ k * (1)) := by
    have := pow_pos pb k
    apply one_div_pos.mpr
    nlinarith
  have hp : (0 : ℚ) ≤ 1 / (2 * (b : ℚ) ^ k * ((a : ℚ))) + 1 / (2 * (b : ℚ) ^ k * (2)) + 1 / (2 * (b : ℚ) ^ k * (2 * (a : ℚ))) := by positivity
  linarith

theorem mono (a b : ℕ) (K k : ℕ) (h : K ≤ k) : (∑ i ∈ Finset.range (K + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (a : ℚ)) + 1))) ≤ (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (a : ℚ)) + 1))) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)

theorem antiS (a b a' b' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (k : ℕ) : (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (a : ℚ)) + 1))) ≤ (∑ i ∈ Finset.range (k + 1), (1 / ((b' : ℚ) ^ i * (1) + 1) + 1 / ((b' : ℚ) ^ i * ((a' : ℚ)) + 1) + 1 / ((b' : ℚ) ^ i * (2) + 1) + 1 / ((b' : ℚ) ^ i * (2 * (a' : ℚ)) + 1))) := by
  gcongr

theorem antiU (a b a' b' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (pa' : 0 < a') (pb' : 0 < b') (K : ℕ) : ((∑ i ∈ Finset.range (K + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (a : ℚ)) + 1))) + (1 / (2 * (b : ℚ) ^ K * (1)) + 1 / (2 * (b : ℚ) ^ K * ((a : ℚ))) + 1 / (2 * (b : ℚ) ^ K * (2)) + 1 / (2 * (b : ℚ) ^ K * (2 * (a : ℚ))))) ≤ ((∑ i ∈ Finset.range (K + 1), (1 / ((b' : ℚ) ^ i * (1) + 1) + 1 / ((b' : ℚ) ^ i * ((a' : ℚ)) + 1) + 1 / ((b' : ℚ) ^ i * (2) + 1) + 1 / ((b' : ℚ) ^ i * (2 * (a' : ℚ)) + 1))) + (1 / (2 * (b' : ℚ) ^ K * (1)) + 1 / (2 * (b' : ℚ) ^ K * ((a' : ℚ))) + 1 / (2 * (b' : ℚ) ^ K * (2)) + 1 / (2 * (b' : ℚ) ^ K * (2 * (a' : ℚ))))) := by
  have qa : (0 : ℚ) < (a' : ℚ) := by exact_mod_cast pa'
  have qb : (0 : ℚ) < (b' : ℚ) := by exact_mod_cast pb'
  gcongr
  all_goals (apply_rules [mul_pos, pow_pos] <;> first | assumption | norm_num)

theorem P3_18 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 18) : v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 := by
  have key : ∀ w, 3 ≤ w → w < 18 → w.Prime → w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 := by decide +kernel
  exact key v h1 h2 hv

theorem P12_42 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 42) : v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 := by
  have key : ∀ w, 12 ≤ w → w < 42 → w.Prime → w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 := by decide +kernel
  exact key v h1 h2 hv

theorem P14_29 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 29) : v = 17 ∨ v = 19 ∨ v = 23 := by
  have key : ∀ w, 14 ≤ w → w < 29 → w.Prime → w = 17 ∨ w = 19 ∨ w = 23 := by decide +kernel
  exact key v h1 h2 hv

theorem P18_20 (v : ℕ) (hv : v.Prime) (h1 : 18 ≤ v) (h2 : v < 20) : v = 19 := by
  have key : ∀ w, 18 ≤ w → w < 20 → w.Prime → w = 19 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (k : ℕ) (hk : 3 ≤ k) :
    (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (a : ℚ)) + 1))) ≠ 1 := by
  rcases le_or_gt 18 a with h | h
  · exact ne_of_lt (lt_trans (tail a b (by omega) (by omega) (by omega) 3 k hk)
      (lt_of_le_of_lt (antiU a b 18 20 h (by omega) (by norm_num) (by norm_num) 3)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
  · rcases P3_18 a ha (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl
    · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (3 : ℚ)) + 1))) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        have hp : (0 : ℚ) ≤ 1 / ((b : ℚ) ^ 1 * (1) + 1) + 1 / ((b : ℚ) ^ 2 * (1) + 1) + 1 / ((b : ℚ) ^ 3 * (1) + 1) + 1 / ((b : ℚ) ^ 1 * ((3 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 2 * ((3 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 3 * ((3 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 1 * (2) + 1) + 1 / ((b : ℚ) ^ 2 * (2) + 1) + 1 / ((b : ℚ) ^ 3 * (2) + 1) + 1 / ((b : ℚ) ^ 1 * (2 * (3 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 2 * (2 * (3 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 3 * (2 * (3 : ℚ)) + 1) := by positivity
        norm_num at hp ⊢ <;> linarith
      exact ne_of_gt (lt_of_lt_of_le hl (mono 3 b 3 k hk))
    · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (5 : ℚ)) + 1))) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        have hp : (0 : ℚ) ≤ 1 / ((b : ℚ) ^ 1 * (1) + 1) + 1 / ((b : ℚ) ^ 2 * (1) + 1) + 1 / ((b : ℚ) ^ 3 * (1) + 1) + 1 / ((b : ℚ) ^ 1 * ((5 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 2 * ((5 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 3 * ((5 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 1 * (2) + 1) + 1 / ((b : ℚ) ^ 2 * (2) + 1) + 1 / ((b : ℚ) ^ 3 * (2) + 1) + 1 / ((b : ℚ) ^ 1 * (2 * (5 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 2 * (2 * (5 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 3 * (2 * (5 : ℚ)) + 1) := by positivity
        norm_num at hp ⊢ <;> linarith
      exact ne_of_gt (lt_of_lt_of_le hl (mono 5 b 3 k hk))
    · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((7 : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (7 : ℚ)) + 1))) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        have hp : (0 : ℚ) ≤ 1 / ((b : ℚ) ^ 1 * (1) + 1) + 1 / ((b : ℚ) ^ 2 * (1) + 1) + 1 / ((b : ℚ) ^ 3 * (1) + 1) + 1 / ((b : ℚ) ^ 1 * ((7 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 2 * ((7 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 3 * ((7 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 1 * (2) + 1) + 1 / ((b : ℚ) ^ 2 * (2) + 1) + 1 / ((b : ℚ) ^ 3 * (2) + 1) + 1 / ((b : ℚ) ^ 1 * (2 * (7 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 2 * (2 * (7 : ℚ)) + 1) + 1 / ((b : ℚ) ^ 3 * (2 * (7 : ℚ)) + 1) := by positivity
        norm_num at hp ⊢ <;> linarith
      exact ne_of_gt (lt_of_lt_of_le hl (mono 7 b 3 k hk))
    · rcases le_or_gt 42 b with h | h
      · exact ne_of_lt (lt_trans (tail 11 b (by omega) (by omega) (by omega) 3 k hk)
          (lt_of_le_of_lt (antiU 11 b 11 42 le_rfl h (by norm_num) (by norm_num) 3)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
      · rcases P12_42 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((13 : ℚ) ^ i * (1) + 1) + 1 / ((13 : ℚ) ^ i * ((11 : ℚ)) + 1) + 1 / ((13 : ℚ) ^ i * (2) + 1) + 1 / ((13 : ℚ) ^ i * (2 * (11 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 13 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((17 : ℚ) ^ i * (1) + 1) + 1 / ((17 : ℚ) ^ i * ((11 : ℚ)) + 1) + 1 / ((17 : ℚ) ^ i * (2) + 1) + 1 / ((17 : ℚ) ^ i * (2 * (11 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 17 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((19 : ℚ) ^ i * (1) + 1) + 1 / ((19 : ℚ) ^ i * ((11 : ℚ)) + 1) + 1 / ((19 : ℚ) ^ i * (2) + 1) + 1 / ((19 : ℚ) ^ i * (2 * (11 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 19 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((23 : ℚ) ^ i * (1) + 1) + 1 / ((23 : ℚ) ^ i * ((11 : ℚ)) + 1) + 1 / ((23 : ℚ) ^ i * (2) + 1) + 1 / ((23 : ℚ) ^ i * (2 * (11 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 23 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((29 : ℚ) ^ i * (1) + 1) + 1 / ((29 : ℚ) ^ i * ((11 : ℚ)) + 1) + 1 / ((29 : ℚ) ^ i * (2) + 1) + 1 / ((29 : ℚ) ^ i * (2 * (11 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 29 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((31 : ℚ) ^ i * (1) + 1) + 1 / ((31 : ℚ) ^ i * ((11 : ℚ)) + 1) + 1 / ((31 : ℚ) ^ i * (2) + 1) + 1 / ((31 : ℚ) ^ i * (2 * (11 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 31 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((37 : ℚ) ^ i * (1) + 1) + 1 / ((37 : ℚ) ^ i * ((11 : ℚ)) + 1) + 1 / ((37 : ℚ) ^ i * (2) + 1) + 1 / ((37 : ℚ) ^ i * (2 * (11 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 37 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((41 : ℚ) ^ i * (1) + 1) + 1 / ((41 : ℚ) ^ i * ((11 : ℚ)) + 1) + 1 / ((41 : ℚ) ^ i * (2) + 1) + 1 / ((41 : ℚ) ^ i * (2 * (11 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 41 3 k hk))
    · rcases le_or_gt 29 b with h | h
      · exact ne_of_lt (lt_trans (tail 13 b (by omega) (by omega) (by omega) 3 k hk)
          (lt_of_le_of_lt (antiU 13 b 13 29 le_rfl h (by norm_num) (by norm_num) 3)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
      · rcases P14_29 b hb (by omega) h with rfl | rfl | rfl
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((17 : ℚ) ^ i * (1) + 1) + 1 / ((17 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((17 : ℚ) ^ i * (2) + 1) + 1 / ((17 : ℚ) ^ i * (2 * (13 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 13 17 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((19 : ℚ) ^ i * (1) + 1) + 1 / ((19 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((19 : ℚ) ^ i * (2) + 1) + 1 / ((19 : ℚ) ^ i * (2 * (13 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 13 19 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((23 : ℚ) ^ i * (1) + 1) + 1 / ((23 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((23 : ℚ) ^ i * (2) + 1) + 1 / ((23 : ℚ) ^ i * (2 * (13 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 13 23 3 k hk))
    · rcases le_or_gt 20 b with h | h
      · exact ne_of_lt (lt_trans (tail 17 b (by omega) (by omega) (by omega) 3 k hk)
          (lt_of_le_of_lt (antiU 17 b 17 20 le_rfl h (by norm_num) (by norm_num) 3)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
      · rcases P18_20 b hb (by omega) h with rfl
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((19 : ℚ) ^ i * (1) + 1) + 1 / ((19 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((19 : ℚ) ^ i * (2) + 1) + 1 / ((19 : ℚ) ^ i * (2 * (17 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 17 19 3 k hk))

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b k : ℕ) (ha : a.Prime) (hb : b.Prime) (ta : 2 < a) (tb : 2 < b) (kb : a < b) :
    ∑ d ∈ ((2 * a * b ^ k : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (a : ℚ)) + 1))) := by
  rw [show 2 * a * b ^ k = (2 * a) * b ^ k by ring]
  rw [sum_div_mul (Nat.Coprime.pow_right k (Nat.Coprime.mul ((Nat.coprime_primes Nat.prime_two hb).2 (by omega)) ((Nat.coprime_primes ha hb).2 (by omega)))), Nat.divisors_prime_pow hb k]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_div_mul ((Nat.coprime_primes Nat.prime_two ha).2 (by omega))]
  rw [Nat.prime_two.divisors, ha.divisors]
  simp only [Finset.sum_pair (show (1 : ℕ) ≠ 2 by omega), Finset.sum_pair (show (1 : ℕ) ≠ a by omega)]
  push_cast
  ring

theorem pat (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (ta : 2 < a) (tb : 2 < b) (kb : a < b) (k : ℕ) (hk : 3 ≤ k) (z : ℤ) :
    ∑ d ∈ ((2 * a * b ^ k : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b k ha hb ta tb kb] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have h0 : (0 : ℚ) < (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (a : ℚ)) + 1))) := by
    refine lt_of_lt_of_le ?_ (mono a b 0 k (by omega))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    positivity
  have h2 : (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * (2) + 1) + 1 / ((b : ℚ) ^ i * (2 * (a : ℚ)) + 1))) < 2 :=
    lt_trans (tail a b (by omega) (by omega) (by omega) 3 k hk)
      (lt_of_le_of_lt (antiU a b 3 5 (by omega) (by omega) (by norm_num) (by norm_num) 3)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have hne := c1 a b ha hb ma (by omega) mb kb (by omega) k hk
  rw [hz] at h0 h2 hne
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne (by norm_num)
  omega

end OMA315770kD

namespace OMA315770kE

theorem geo (x r : ℚ) (hx : 0 < x) (hr : 3 ≤ r) (K k : ℕ) (h : K ≤ k) :
    (∑ i ∈ Finset.range (k + 1), 1 / (r ^ i * x + 1)) + 1 / (2 * r ^ k * x) ≤
    (∑ i ∈ Finset.range (K + 1), 1 / (r ^ i * x + 1)) + 1 / (2 * r ^ K * x) := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    rw [Finset.sum_range_succ]
    have hy : 0 < r ^ k * x := by positivity
    have e1 : 1 / (r ^ (k + 1) * x + 1) ≤ 1 / (r * (r ^ k * x)) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_succ]; nlinarith
    have e2 : 1 / (r * (r ^ k * x)) + 1 / (2 * r ^ (k + 1) * x) ≤ 1 / (2 * r ^ k * x) := by
      have hr0 : r ≠ 0 := by linarith
      have hrk : r ^ k ≠ 0 := by positivity
      have hx0 : x ≠ 0 := hx.ne'
      rw [show 1 / (r * (r ^ k * x)) + 1 / (2 * r ^ (k + 1) * x) = 3 / r * (1 / (2 * r ^ k * x)) by
        rw [pow_succ]; field_simp; ring]
      have h3 : 3 / r ≤ 1 := by rw [div_le_one (by linarith)]; exact hr
      have h0 : 0 ≤ 1 / (2 * r ^ k * x) := by positivity
      nlinarith
    linarith

theorem tail (a b : ℕ) (oa : 1 ≤ a) (ob : 1 ≤ b) (hR : 3 ≤ a) (K k : ℕ) (h : K ≤ k) :
    (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * (2) + 1) + 1 / ((a : ℚ) ^ i * (2 * (b : ℚ)) + 1))) < ((∑ i ∈ Finset.range (K + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * (2) + 1) + 1 / ((a : ℚ) ^ i * (2 * (b : ℚ)) + 1))) + (1 / (2 * (a : ℚ) ^ K * (1)) + 1 / (2 * (a : ℚ) ^ K * ((b : ℚ))) + 1 / (2 * (a : ℚ) ^ K * (2)) + 1 / (2 * (a : ℚ) ^ K * (2 * (b : ℚ))))) := by
  have hr : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast hR
  have pa : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have pb : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  simp only [Finset.sum_add_distrib]
  have g0 := geo (1) (a : ℚ) one_pos hr K k h
  have g1 := geo ((b : ℚ)) (a : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have g2 := geo (2) (a : ℚ) (by norm_num) hr K k h
  have g3 := geo (2 * (b : ℚ)) (a : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have hp1 : (0 : ℚ) < 1 / (2 * (a : ℚ) ^ k * (1)) := by
    have := pow_pos pa k
    apply one_div_pos.mpr
    nlinarith
  have hp : (0 : ℚ) ≤ 1 / (2 * (a : ℚ) ^ k * ((b : ℚ))) + 1 / (2 * (a : ℚ) ^ k * (2)) + 1 / (2 * (a : ℚ) ^ k * (2 * (b : ℚ))) := by positivity
  linarith

theorem mono (a b : ℕ) (K k : ℕ) (h : K ≤ k) : (∑ i ∈ Finset.range (K + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * (2) + 1) + 1 / ((a : ℚ) ^ i * (2 * (b : ℚ)) + 1))) ≤ (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * (2) + 1) + 1 / ((a : ℚ) ^ i * (2 * (b : ℚ)) + 1))) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)

theorem antiS (a b a' b' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (k : ℕ) : (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * (2) + 1) + 1 / ((a : ℚ) ^ i * (2 * (b : ℚ)) + 1))) ≤ (∑ i ∈ Finset.range (k + 1), (1 / ((a' : ℚ) ^ i * (1) + 1) + 1 / ((a' : ℚ) ^ i * ((b' : ℚ)) + 1) + 1 / ((a' : ℚ) ^ i * (2) + 1) + 1 / ((a' : ℚ) ^ i * (2 * (b' : ℚ)) + 1))) := by
  gcongr

theorem antiU (a b a' b' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (pa' : 0 < a') (pb' : 0 < b') (K : ℕ) : ((∑ i ∈ Finset.range (K + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * (2) + 1) + 1 / ((a : ℚ) ^ i * (2 * (b : ℚ)) + 1))) + (1 / (2 * (a : ℚ) ^ K * (1)) + 1 / (2 * (a : ℚ) ^ K * ((b : ℚ))) + 1 / (2 * (a : ℚ) ^ K * (2)) + 1 / (2 * (a : ℚ) ^ K * (2 * (b : ℚ))))) ≤ ((∑ i ∈ Finset.range (K + 1), (1 / ((a' : ℚ) ^ i * (1) + 1) + 1 / ((a' : ℚ) ^ i * ((b' : ℚ)) + 1) + 1 / ((a' : ℚ) ^ i * (2) + 1) + 1 / ((a' : ℚ) ^ i * (2 * (b' : ℚ)) + 1))) + (1 / (2 * (a' : ℚ) ^ K * (1)) + 1 / (2 * (a' : ℚ) ^ K * ((b' : ℚ))) + 1 / (2 * (a' : ℚ) ^ K * (2)) + 1 / (2 * (a' : ℚ) ^ K * (2 * (b' : ℚ))))) := by
  have qa : (0 : ℚ) < (a' : ℚ) := by exact_mod_cast pa'
  have qb : (0 : ℚ) < (b' : ℚ) := by exact_mod_cast pb'
  gcongr
  all_goals (apply_rules [mul_pos, pow_pos] <;> first | assumption | norm_num)

theorem P3_18 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 18) : v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 := by
  have key : ∀ w, 3 ≤ w → w < 18 → w.Prime → w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 := by decide +kernel
  exact key v h1 h2 hv

theorem P12_64 (v : ℕ) (hv : v.Prime) (h1 : 12 ≤ v) (h2 : v < 64) : v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 := by
  have key : ∀ w, 12 ≤ w → w < 64 → w.Prime → w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 := by decide +kernel
  exact key v h1 h2 hv

theorem P14_33 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 33) : v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 := by
  have key : ∀ w, 14 ≤ w → w < 33 → w.Prime → w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 := by decide +kernel
  exact key v h1 h2 hv

theorem P18_20 (v : ℕ) (hv : v.Prime) (h1 : 18 ≤ v) (h2 : v < 20) : v = 19 := by
  have key : ∀ w, 18 ≤ w → w < 20 → w.Prime → w = 19 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (k : ℕ) (hk : 3 ≤ k) :
    (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * (2) + 1) + 1 / ((a : ℚ) ^ i * (2 * (b : ℚ)) + 1))) ≠ 1 := by
  rcases le_or_gt 18 a with h | h
  · exact ne_of_lt (lt_trans (tail a b (by omega) (by omega) (by omega) 3 k hk)
      (lt_of_le_of_lt (antiU a b 18 20 h (by omega) (by norm_num) (by norm_num) 3)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
  · rcases P3_18 a ha (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl
    · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * (2) + 1) + 1 / ((3 : ℚ) ^ i * (2 * (b : ℚ)) + 1))) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        have hp : (0 : ℚ) ≤ 1 / ((3 : ℚ) ^ 0 * ((b : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 1 * ((b : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 2 * ((b : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 3 * ((b : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 0 * (2 * (b : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 1 * (2 * (b : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 2 * (2 * (b : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 3 * (2 * (b : ℚ)) + 1) := by positivity
        norm_num at hp ⊢ <;> linarith
      exact ne_of_gt (lt_of_lt_of_le hl (mono 3 b 3 k hk))
    · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((5 : ℚ) ^ i * (1) + 1) + 1 / ((5 : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((5 : ℚ) ^ i * (2) + 1) + 1 / ((5 : ℚ) ^ i * (2 * (b : ℚ)) + 1))) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        have hp : (0 : ℚ) ≤ 1 / ((5 : ℚ) ^ 0 * ((b : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 1 * ((b : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 2 * ((b : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 3 * ((b : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 0 * (2 * (b : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 1 * (2 * (b : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 2 * (2 * (b : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 3 * (2 * (b : ℚ)) + 1) := by positivity
        norm_num at hp ⊢ <;> linarith
      exact ne_of_gt (lt_of_lt_of_le hl (mono 5 b 3 k hk))
    · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((7 : ℚ) ^ i * (1) + 1) + 1 / ((7 : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * (2) + 1) + 1 / ((7 : ℚ) ^ i * (2 * (b : ℚ)) + 1))) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        have hp : (0 : ℚ) ≤ 1 / ((7 : ℚ) ^ 0 * ((b : ℚ)) + 1) + 1 / ((7 : ℚ) ^ 1 * ((b : ℚ)) + 1) + 1 / ((7 : ℚ) ^ 2 * ((b : ℚ)) + 1) + 1 / ((7 : ℚ) ^ 3 * ((b : ℚ)) + 1) + 1 / ((7 : ℚ) ^ 0 * (2 * (b : ℚ)) + 1) + 1 / ((7 : ℚ) ^ 1 * (2 * (b : ℚ)) + 1) + 1 / ((7 : ℚ) ^ 2 * (2 * (b : ℚ)) + 1) + 1 / ((7 : ℚ) ^ 3 * (2 * (b : ℚ)) + 1) := by positivity
        norm_num at hp ⊢ <;> linarith
      exact ne_of_gt (lt_of_lt_of_le hl (mono 7 b 3 k hk))
    · rcases le_or_gt 64 b with h | h
      · exact ne_of_lt (lt_trans (tail 11 b (by omega) (by omega) (by omega) 3 k hk)
          (lt_of_le_of_lt (antiU 11 b 11 64 le_rfl h (by norm_num) (by norm_num) 3)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
      · rcases P12_64 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (13 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 13 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (17 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 17 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (19 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 19 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((23 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (23 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 23 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((29 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (29 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 29 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((31 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (31 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 31 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((37 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (37 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 37 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((41 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (41 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 41 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((43 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (43 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 43 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((47 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (47 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 47 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((53 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (53 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 53 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((59 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (59 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 59 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((61 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * (2) + 1) + 1 / ((11 : ℚ) ^ i * (2 * (61 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 11 61 3 k hk))
    · rcases le_or_gt 33 b with h | h
      · exact ne_of_lt (lt_trans (tail 13 b (by omega) (by omega) (by omega) 3 k hk)
          (lt_of_le_of_lt (antiU 13 b 13 33 le_rfl h (by norm_num) (by norm_num) 3)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
      · rcases P14_33 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((13 : ℚ) ^ i * (1) + 1) + 1 / ((13 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((13 : ℚ) ^ i * (2) + 1) + 1 / ((13 : ℚ) ^ i * (2 * (17 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 13 17 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((13 : ℚ) ^ i * (1) + 1) + 1 / ((13 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((13 : ℚ) ^ i * (2) + 1) + 1 / ((13 : ℚ) ^ i * (2 * (19 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 13 19 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((13 : ℚ) ^ i * (1) + 1) + 1 / ((13 : ℚ) ^ i * ((23 : ℚ)) + 1) + 1 / ((13 : ℚ) ^ i * (2) + 1) + 1 / ((13 : ℚ) ^ i * (2 * (23 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 13 23 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((13 : ℚ) ^ i * (1) + 1) + 1 / ((13 : ℚ) ^ i * ((29 : ℚ)) + 1) + 1 / ((13 : ℚ) ^ i * (2) + 1) + 1 / ((13 : ℚ) ^ i * (2 * (29 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 13 29 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((13 : ℚ) ^ i * (1) + 1) + 1 / ((13 : ℚ) ^ i * ((31 : ℚ)) + 1) + 1 / ((13 : ℚ) ^ i * (2) + 1) + 1 / ((13 : ℚ) ^ i * (2 * (31 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 13 31 3 k hk))
    · rcases le_or_gt 20 b with h | h
      · exact ne_of_lt (lt_trans (tail 17 b (by omega) (by omega) (by omega) 3 k hk)
          (lt_of_le_of_lt (antiU 17 b 17 20 le_rfl h (by norm_num) (by norm_num) 3)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
      · rcases P18_20 b hb (by omega) h with rfl
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((17 : ℚ) ^ i * (1) + 1) + 1 / ((17 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((17 : ℚ) ^ i * (2) + 1) + 1 / ((17 : ℚ) ^ i * (2 * (19 : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num at ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 17 19 3 k hk))

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b k : ℕ) (ha : a.Prime) (hb : b.Prime) (ta : 2 < a) (tb : 2 < b) (kb : a < b) :
    ∑ d ∈ ((2 * a ^ k * b : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * (2) + 1) + 1 / ((a : ℚ) ^ i * (2 * (b : ℚ)) + 1))) := by
  rw [show 2 * a ^ k * b = (2 * b) * a ^ k by ring]
  rw [sum_div_mul (Nat.Coprime.pow_right k (Nat.Coprime.mul ((Nat.coprime_primes Nat.prime_two ha).2 (by omega)) ((Nat.coprime_primes hb ha).2 (by omega)))), Nat.divisors_prime_pow ha k]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_div_mul ((Nat.coprime_primes Nat.prime_two hb).2 (by omega))]
  rw [Nat.prime_two.divisors, hb.divisors]
  simp only [Finset.sum_pair (show (1 : ℕ) ≠ 2 by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega)]
  push_cast
  ring

theorem pat (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (ta : 2 < a) (tb : 2 < b) (kb : a < b) (k : ℕ) (hk : 3 ≤ k) (z : ℤ) :
    ∑ d ∈ ((2 * a ^ k * b : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b k ha hb ta tb kb] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have h0 : (0 : ℚ) < (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * (2) + 1) + 1 / ((a : ℚ) ^ i * (2 * (b : ℚ)) + 1))) := by
    refine lt_of_lt_of_le ?_ (mono a b 0 k (by omega))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    positivity
  have h2 : (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * (2) + 1) + 1 / ((a : ℚ) ^ i * (2 * (b : ℚ)) + 1))) < 2 :=
    lt_trans (tail a b (by omega) (by omega) (by omega) 3 k hk)
      (lt_of_le_of_lt (antiU a b 3 5 (by omega) (by omega) (by norm_num) (by norm_num) 3)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have hne := c1 a b ha hb ma (by omega) mb kb (by omega) k hk
  rw [hz] at h0 h2 hne
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne (by norm_num)
  omega

end OMA315770kE

namespace OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1

-- Exactly three distinct primes, outside the families proved in main.
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ≤ n.primeFactors.card →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 * p * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 4 * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 2 * p * q * r) →
    (¬ ∃ k q e : ℕ, k ∣ n ∧ q.Prime ∧ 0 < e ∧ q ^ e ∣ n / k + 1 ∧ k ≤ q ^ e ∧
      n < (q ^ e + k) * (q ^ e - 1)) →
    Even n →
    (¬ ∃ a p q : ℕ, 3 ≤ a ∧ p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 ^ a * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 4 * p * q * r) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = 2 * p * q ^ 2) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = 4 * p * q ^ 2) →
    (¬ ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧
      (n = 2 * a ^ 2 * b * c ∨ n = 2 * a * b ^ 2 * c ∨ n = 2 * a * b * c ^ 2)) →
    (¬ ∃ a b k : ℕ, a.Prime ∧ b.Prime ∧ 2 < a ∧ a < b ∧ 3 ≤ k ∧
      (n = 2 * a * b ^ k ∨ n = 2 * a ^ k * b)) →
    n.primeFactors.card = 3 →
    ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

-- At least four distinct primes, outside the families proved in main.
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ≤ n.primeFactors.card →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 * p * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 4 * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 2 * p * q * r) →
    (¬ ∃ k q e : ℕ, k ∣ n ∧ q.Prime ∧ 0 < e ∧ q ^ e ∣ n / k + 1 ∧ k ≤ q ^ e ∧
      n < (q ^ e + k) * (q ^ e - 1)) →
    Even n →
    (¬ ∃ a p q : ℕ, 3 ≤ a ∧ p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 ^ a * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 4 * p * q * r) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = 2 * p * q ^ 2) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 2 < q ∧ p ≠ q ∧ n = 4 * p * q ^ 2) →
    (¬ ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧
      (n = 2 * a ^ 2 * b * c ∨ n = 2 * a * b ^ 2 * c ∨ n = 2 * a * b * c ^ 2)) →
    (¬ ∃ a b k : ℕ, a.Prime ∧ b.Prime ∧ 2 < a ∧ a < b ∧ 3 ≤ k ∧
      (n = 2 * a * b ^ k ∨ n = 2 * a ^ k * b)) →
    4 ≤ n.primeFactors.card →
    ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

theorem main : H1 → H2 → OMA.R_mo_315770_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 z
  by_cases kf : ∃ a b k : ℕ, a.Prime ∧ b.Prime ∧ 2 < a ∧ a < b ∧ 3 ≤ k ∧
      (n = 2 * a * b ^ k ∨ n = 2 * a ^ k * b)
  · obtain ⟨a, b, k, ha, hb, ta, kb, hk, h | h⟩ := kf
    · subst h
      exact OMA315770kD.pat a b ha hb ta (by omega) kb k hk z
    · subst h
      exact OMA315770kE.pat a b ha hb ta (by omega) kb k hk z
  rcases (by omega : n.primeFactors.card = 3 ∨ 4 ≤ n.primeFactors.card) with h3 | h4
  · exact h1 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 kf h3 z
  · exact h2 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 kf h4 z

end OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1
