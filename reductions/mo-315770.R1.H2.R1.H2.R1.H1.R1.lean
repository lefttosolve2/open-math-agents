import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mo-315770.R1.H2.R1.H2.R1.H1.R1 of step mo-315770.R1.H2.R1.H2.R1.H1 (MathOverflow 315770, the odd remainder of reduction
-- mo-315770.R1.H2.R1.H2.R1). Each H becomes its own step once this file is accepted.
--
-- What main proves outright: the step for n = a b c^k, a b^k c, a^k b c with odd primes a < b < c and k >= 3.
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

namespace OMA315770kA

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

theorem tail (a b c : ℕ) (oa : 1 ≤ a) (ob : 1 ≤ b) (oc : 1 ≤ c) (hR : 3 ≤ c) (K k : ℕ) (h : K ≤ k) :
    (∑ i ∈ Finset.range (k + 1), (1 / ((c : ℚ) ^ i * (1) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ) * (b : ℚ)) + 1))) < ((∑ i ∈ Finset.range (K + 1), (1 / ((c : ℚ) ^ i * (1) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ) * (b : ℚ)) + 1))) + (1 / (2 * (c : ℚ) ^ K * (1)) + 1 / (2 * (c : ℚ) ^ K * ((a : ℚ))) + 1 / (2 * (c : ℚ) ^ K * ((b : ℚ))) + 1 / (2 * (c : ℚ) ^ K * ((a : ℚ) * (b : ℚ))))) := by
  have hr : (3 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hR
  have pa : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have pb : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  have pc : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (by omega : 0 < c)
  simp only [Finset.sum_add_distrib]
  have g0 := geo (1) (c : ℚ) one_pos hr K k h
  have g1 := geo ((a : ℚ)) (c : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have g2 := geo ((b : ℚ)) (c : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have g3 := geo ((a : ℚ) * (b : ℚ)) (c : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have hp1 : (0 : ℚ) < 1 / (2 * (c : ℚ) ^ k * (1)) := by
    have := pow_pos pc k
    apply one_div_pos.mpr
    nlinarith
  have hp : (0 : ℚ) ≤ 1 / (2 * (c : ℚ) ^ k * ((a : ℚ))) + 1 / (2 * (c : ℚ) ^ k * ((b : ℚ))) + 1 / (2 * (c : ℚ) ^ k * ((a : ℚ) * (b : ℚ))) := by positivity
  linarith

theorem mono (a b c : ℕ) (K k : ℕ) (h : K ≤ k) : (∑ i ∈ Finset.range (K + 1), (1 / ((c : ℚ) ^ i * (1) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ) * (b : ℚ)) + 1))) ≤ (∑ i ∈ Finset.range (k + 1), (1 / ((c : ℚ) ^ i * (1) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ) * (b : ℚ)) + 1))) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)

theorem antiS (a b c a' b' c' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (k : ℕ) : (∑ i ∈ Finset.range (k + 1), (1 / ((c : ℚ) ^ i * (1) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ) * (b : ℚ)) + 1))) ≤ (∑ i ∈ Finset.range (k + 1), (1 / ((c' : ℚ) ^ i * (1) + 1) + 1 / ((c' : ℚ) ^ i * ((a' : ℚ)) + 1) + 1 / ((c' : ℚ) ^ i * ((b' : ℚ)) + 1) + 1 / ((c' : ℚ) ^ i * ((a' : ℚ) * (b' : ℚ)) + 1))) := by
  gcongr

theorem antiU (a b c a' b' c' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (pa' : 0 < a') (pb' : 0 < b') (pc' : 0 < c') (K : ℕ) : ((∑ i ∈ Finset.range (K + 1), (1 / ((c : ℚ) ^ i * (1) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ) * (b : ℚ)) + 1))) + (1 / (2 * (c : ℚ) ^ K * (1)) + 1 / (2 * (c : ℚ) ^ K * ((a : ℚ))) + 1 / (2 * (c : ℚ) ^ K * ((b : ℚ))) + 1 / (2 * (c : ℚ) ^ K * ((a : ℚ) * (b : ℚ))))) ≤ ((∑ i ∈ Finset.range (K + 1), (1 / ((c' : ℚ) ^ i * (1) + 1) + 1 / ((c' : ℚ) ^ i * ((a' : ℚ)) + 1) + 1 / ((c' : ℚ) ^ i * ((b' : ℚ)) + 1) + 1 / ((c' : ℚ) ^ i * ((a' : ℚ) * (b' : ℚ)) + 1))) + (1 / (2 * (c' : ℚ) ^ K * (1)) + 1 / (2 * (c' : ℚ) ^ K * ((a' : ℚ))) + 1 / (2 * (c' : ℚ) ^ K * ((b' : ℚ))) + 1 / (2 * (c' : ℚ) ^ K * ((a' : ℚ) * (b' : ℚ))))) := by
  have qa : (0 : ℚ) < (a' : ℚ) := by exact_mod_cast pa'
  have qb : (0 : ℚ) < (b' : ℚ) := by exact_mod_cast pb'
  have qc : (0 : ℚ) < (c' : ℚ) := by exact_mod_cast pc'
  gcongr
  all_goals (apply_rules [mul_pos, pow_pos] <;> first | assumption | norm_num)

theorem P3_5 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 5) : v = 3 := by
  have key : ∀ w, 3 ≤ w → w < 5 → w.Prime → w = 3 := by decide +kernel
  exact key v h1 h2 hv

theorem P4_10 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 10) : v = 5 ∨ v = 7 := by
  have key : ∀ w, 4 ≤ w → w < 10 → w.Prime → w = 5 ∨ w = 7 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_78 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 78) : v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 := by
  have key : ∀ w, 6 ≤ w → w < 78 → w.Prime → w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 := by decide +kernel
  exact key v h1 h2 hv

theorem P8_20 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 20) : v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 := by
  have key : ∀ w, 8 ≤ w → w < 20 → w.Prime → w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (k : ℕ) (hk : 3 ≤ k) :
    (∑ i ∈ Finset.range (k + 1), (1 / ((c : ℚ) ^ i * (1) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ) * (b : ℚ)) + 1))) ≠ 1 := by
  rcases le_or_gt 5 a with h | h
  · exact ne_of_lt (lt_trans (tail a b c (by omega) (by omega) (by omega) (by omega) 3 k hk)
      (lt_of_le_of_lt (antiU a b c 5 7 9 h (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) 3)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
  · rcases P3_5 a ha (by omega) h with rfl
    · rcases le_or_gt 10 b with h | h
      · exact ne_of_lt (lt_trans (tail 3 b c (by omega) (by omega) (by omega) (by omega) 3 k hk)
          (lt_of_le_of_lt (antiU 3 b c 3 10 12 le_rfl h (by omega) (by norm_num) (by norm_num) (by norm_num) 3)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
      · rcases P4_10 b hb (by omega) h with rfl | rfl
        · rcases le_or_gt 78 c with h | h
          · exact ne_of_lt (lt_trans (tail 3 5 c (by omega) (by omega) (by omega) (by omega) 3 k hk)
              (lt_of_le_of_lt (antiU 3 5 c 3 5 78 le_rfl le_rfl h (by norm_num) (by norm_num) (by norm_num) 3)
                (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
          · rcases P6_78 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((7 : ℚ) ^ i * (1) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 7 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 11 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((13 : ℚ) ^ i * (1) + 1) + 1 / ((13 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((13 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((13 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 13 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((17 : ℚ) ^ i * (1) + 1) + 1 / ((17 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((17 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((17 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 17 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((19 : ℚ) ^ i * (1) + 1) + 1 / ((19 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((19 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((19 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 19 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((23 : ℚ) ^ i * (1) + 1) + 1 / ((23 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((23 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((23 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 23 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((29 : ℚ) ^ i * (1) + 1) + 1 / ((29 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((29 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((29 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 29 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((31 : ℚ) ^ i * (1) + 1) + 1 / ((31 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((31 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((31 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 31 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((37 : ℚ) ^ i * (1) + 1) + 1 / ((37 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((37 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((37 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 37 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((41 : ℚ) ^ i * (1) + 1) + 1 / ((41 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((41 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((41 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 41 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((43 : ℚ) ^ i * (1) + 1) + 1 / ((43 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((43 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((43 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 43 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((47 : ℚ) ^ i * (1) + 1) + 1 / ((47 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((47 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((47 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 47 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((53 : ℚ) ^ i * (1) + 1) + 1 / ((53 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((53 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((53 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 53 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((59 : ℚ) ^ i * (1) + 1) + 1 / ((59 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((59 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((59 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 59 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((61 : ℚ) ^ i * (1) + 1) + 1 / ((61 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((61 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((61 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 61 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((67 : ℚ) ^ i * (1) + 1) + 1 / ((67 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((67 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((67 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 67 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((71 : ℚ) ^ i * (1) + 1) + 1 / ((71 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((71 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((71 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 71 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((73 : ℚ) ^ i * (1) + 1) + 1 / ((73 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((73 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((73 : ℚ) ^ i * ((3 : ℚ) * (5 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 73 3 k hk))
        · rcases le_or_gt 20 c with h | h
          · exact ne_of_lt (lt_trans (tail 3 7 c (by omega) (by omega) (by omega) (by omega) 3 k hk)
              (lt_of_le_of_lt (antiU 3 7 c 3 7 20 le_rfl le_rfl h (by norm_num) (by norm_num) (by norm_num) 3)
                (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
          · rcases P8_20 c hc (by omega) h with rfl | rfl | rfl | rfl
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((11 : ℚ) ^ i * (1) + 1) + 1 / ((11 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * ((7 : ℚ)) + 1) + 1 / ((11 : ℚ) ^ i * ((3 : ℚ) * (7 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 7 11 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((13 : ℚ) ^ i * (1) + 1) + 1 / ((13 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((13 : ℚ) ^ i * ((7 : ℚ)) + 1) + 1 / ((13 : ℚ) ^ i * ((3 : ℚ) * (7 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 7 13 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((17 : ℚ) ^ i * (1) + 1) + 1 / ((17 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((17 : ℚ) ^ i * ((7 : ℚ)) + 1) + 1 / ((17 : ℚ) ^ i * ((3 : ℚ) * (7 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 7 17 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((19 : ℚ) ^ i * (1) + 1) + 1 / ((19 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((19 : ℚ) ^ i * ((7 : ℚ)) + 1) + 1 / ((19 : ℚ) ^ i * ((3 : ℚ) * (7 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 7 19 3 k hk))

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c k : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (kb : a < b) (kc : b < c) :
    ∑ d ∈ ((a * b * c ^ k : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = (∑ i ∈ Finset.range (k + 1), (1 / ((c : ℚ) ^ i * (1) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ) * (b : ℚ)) + 1))) := by
  rw [show a * b * c ^ k = (a * b) * c ^ k by ring]
  rw [sum_div_mul (Nat.Coprime.pow_right k (Nat.Coprime.mul ((Nat.coprime_primes ha hc).2 (by omega)) ((Nat.coprime_primes hb hc).2 (by omega)))), Nat.divisors_prime_pow hc k]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_div_mul ((Nat.coprime_primes ha hb).2 (by omega))]
  rw [ha.divisors, hb.divisors]
  simp only [Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ b by omega)]
  push_cast
  ring

theorem pat (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (kb : a < b) (kc : b < c) (k : ℕ) (hk : 3 ≤ k) (z : ℤ) :
    ∑ d ∈ ((a * b * c ^ k : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c k ha hb hc ta tb tc kb kc] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have h0 : (0 : ℚ) < (∑ i ∈ Finset.range (k + 1), (1 / ((c : ℚ) ^ i * (1) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ) * (b : ℚ)) + 1))) := by
    refine lt_of_lt_of_le ?_ (mono a b c 0 k (by omega))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    positivity
  have h2 : (∑ i ∈ Finset.range (k + 1), (1 / ((c : ℚ) ^ i * (1) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((c : ℚ) ^ i * ((a : ℚ) * (b : ℚ)) + 1))) < 2 :=
    lt_trans (tail a b c (by omega) (by omega) (by omega) (by omega) 3 k hk)
      (lt_of_le_of_lt (antiU a b c 3 5 7 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) 3)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have hne := c1 a b c ha hb hc ma (by omega) mb kb (by omega) mc kc (by omega) (by omega) k hk
  rw [hz] at h0 h2 hne
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne (by norm_num)
  omega

end OMA315770kA

namespace OMA315770kB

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

theorem tail (a b c : ℕ) (oa : 1 ≤ a) (ob : 1 ≤ b) (oc : 1 ≤ c) (hR : 3 ≤ b) (K k : ℕ) (h : K ≤ k) :
    (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ) * (c : ℚ)) + 1))) < ((∑ i ∈ Finset.range (K + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ) * (c : ℚ)) + 1))) + (1 / (2 * (b : ℚ) ^ K * (1)) + 1 / (2 * (b : ℚ) ^ K * ((a : ℚ))) + 1 / (2 * (b : ℚ) ^ K * ((c : ℚ))) + 1 / (2 * (b : ℚ) ^ K * ((a : ℚ) * (c : ℚ))))) := by
  have hr : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hR
  have pa : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have pb : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  have pc : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (by omega : 0 < c)
  simp only [Finset.sum_add_distrib]
  have g0 := geo (1) (b : ℚ) one_pos hr K k h
  have g1 := geo ((a : ℚ)) (b : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have g2 := geo ((c : ℚ)) (b : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have g3 := geo ((a : ℚ) * (c : ℚ)) (b : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have hp1 : (0 : ℚ) < 1 / (2 * (b : ℚ) ^ k * (1)) := by
    have := pow_pos pb k
    apply one_div_pos.mpr
    nlinarith
  have hp : (0 : ℚ) ≤ 1 / (2 * (b : ℚ) ^ k * ((a : ℚ))) + 1 / (2 * (b : ℚ) ^ k * ((c : ℚ))) + 1 / (2 * (b : ℚ) ^ k * ((a : ℚ) * (c : ℚ))) := by positivity
  linarith

theorem mono (a b c : ℕ) (K k : ℕ) (h : K ≤ k) : (∑ i ∈ Finset.range (K + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ) * (c : ℚ)) + 1))) ≤ (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ) * (c : ℚ)) + 1))) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)

theorem antiS (a b c a' b' c' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (k : ℕ) : (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ) * (c : ℚ)) + 1))) ≤ (∑ i ∈ Finset.range (k + 1), (1 / ((b' : ℚ) ^ i * (1) + 1) + 1 / ((b' : ℚ) ^ i * ((a' : ℚ)) + 1) + 1 / ((b' : ℚ) ^ i * ((c' : ℚ)) + 1) + 1 / ((b' : ℚ) ^ i * ((a' : ℚ) * (c' : ℚ)) + 1))) := by
  gcongr

theorem antiU (a b c a' b' c' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (pa' : 0 < a') (pb' : 0 < b') (pc' : 0 < c') (K : ℕ) : ((∑ i ∈ Finset.range (K + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ) * (c : ℚ)) + 1))) + (1 / (2 * (b : ℚ) ^ K * (1)) + 1 / (2 * (b : ℚ) ^ K * ((a : ℚ))) + 1 / (2 * (b : ℚ) ^ K * ((c : ℚ))) + 1 / (2 * (b : ℚ) ^ K * ((a : ℚ) * (c : ℚ))))) ≤ ((∑ i ∈ Finset.range (K + 1), (1 / ((b' : ℚ) ^ i * (1) + 1) + 1 / ((b' : ℚ) ^ i * ((a' : ℚ)) + 1) + 1 / ((b' : ℚ) ^ i * ((c' : ℚ)) + 1) + 1 / ((b' : ℚ) ^ i * ((a' : ℚ) * (c' : ℚ)) + 1))) + (1 / (2 * (b' : ℚ) ^ K * (1)) + 1 / (2 * (b' : ℚ) ^ K * ((a' : ℚ))) + 1 / (2 * (b' : ℚ) ^ K * ((c' : ℚ))) + 1 / (2 * (b' : ℚ) ^ K * ((a' : ℚ) * (c' : ℚ))))) := by
  have qa : (0 : ℚ) < (a' : ℚ) := by exact_mod_cast pa'
  have qb : (0 : ℚ) < (b' : ℚ) := by exact_mod_cast pb'
  have qc : (0 : ℚ) < (c' : ℚ) := by exact_mod_cast pc'
  gcongr
  all_goals (apply_rules [mul_pos, pow_pos] <;> first | assumption | norm_num)

theorem P3_5 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 5) : v = 3 := by
  have key : ∀ w, 3 ≤ w → w < 5 → w.Prime → w = 3 := by decide +kernel
  exact key v h1 h2 hv

theorem P4_11 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 11) : v = 5 ∨ v = 7 := by
  have key : ∀ w, 4 ≤ w → w < 11 → w.Prime → w = 5 ∨ w = 7 := by decide +kernel
  exact key v h1 h2 hv

theorem P8_33 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 33) : v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 := by
  have key : ∀ w, 8 ≤ w → w < 33 → w.Prime → w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (k : ℕ) (hk : 3 ≤ k) :
    (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ) * (c : ℚ)) + 1))) ≠ 1 := by
  rcases le_or_gt 5 a with h | h
  · exact ne_of_lt (lt_trans (tail a b c (by omega) (by omega) (by omega) (by omega) 3 k hk)
      (lt_of_le_of_lt (antiU a b c 5 7 9 h (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) 3)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
  · rcases P3_5 a ha (by omega) h with rfl
    · rcases le_or_gt 11 b with h | h
      · exact ne_of_lt (lt_trans (tail 3 b c (by omega) (by omega) (by omega) (by omega) 3 k hk)
          (lt_of_le_of_lt (antiU 3 b c 3 11 13 le_rfl h (by omega) (by norm_num) (by norm_num) (by norm_num) 3)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
      · rcases P4_11 b hb (by omega) h with rfl | rfl
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((5 : ℚ) ^ i * (1) + 1) + 1 / ((5 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((5 : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((5 : ℚ) ^ i * ((3 : ℚ) * (c : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            have hp : (0 : ℚ) ≤ 1 / ((5 : ℚ) ^ 0 * ((c : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 1 * ((c : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 2 * ((c : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 3 * ((c : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 0 * ((3 : ℚ) * (c : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 1 * ((3 : ℚ) * (c : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 2 * ((3 : ℚ) * (c : ℚ)) + 1) + 1 / ((5 : ℚ) ^ 3 * ((3 : ℚ) * (c : ℚ)) + 1) := by positivity
            norm_num at hp ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 c 3 k hk))
        · rcases le_or_gt 33 c with h | h
          · exact ne_of_lt (lt_trans (tail 3 7 c (by omega) (by omega) (by omega) (by omega) 3 k hk)
              (lt_of_le_of_lt (antiU 3 7 c 3 7 33 le_rfl le_rfl h (by norm_num) (by norm_num) (by norm_num) 3)
                (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
          · rcases P8_33 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((7 : ℚ) ^ i * (1) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((11 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ) * (11 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 7 11 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((7 : ℚ) ^ i * (1) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ) * (13 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 7 13 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((7 : ℚ) ^ i * (1) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ) * (17 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 7 17 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((7 : ℚ) ^ i * (1) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ) * (19 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 7 19 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((7 : ℚ) ^ i * (1) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((23 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ) * (23 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 7 23 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((7 : ℚ) ^ i * (1) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((29 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ) * (29 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 7 29 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((7 : ℚ) ^ i * (1) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((31 : ℚ)) + 1) + 1 / ((7 : ℚ) ^ i * ((3 : ℚ) * (31 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 7 31 3 k hk))

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c k : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (kb : a < b) (kc : b < c) :
    ∑ d ∈ ((a * b ^ k * c : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ) * (c : ℚ)) + 1))) := by
  rw [show a * b ^ k * c = (a * c) * b ^ k by ring]
  rw [sum_div_mul (Nat.Coprime.pow_right k (Nat.Coprime.mul ((Nat.coprime_primes ha hb).2 (by omega)) ((Nat.coprime_primes hc hb).2 (by omega)))), Nat.divisors_prime_pow hb k]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_div_mul ((Nat.coprime_primes ha hc).2 (by omega))]
  rw [ha.divisors, hc.divisors]
  simp only [Finset.sum_pair (show (1 : ℕ) ≠ a by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega)]
  push_cast
  ring

theorem pat (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (kb : a < b) (kc : b < c) (k : ℕ) (hk : 3 ≤ k) (z : ℤ) :
    ∑ d ∈ ((a * b ^ k * c : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c k ha hb hc ta tb tc kb kc] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have h0 : (0 : ℚ) < (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ) * (c : ℚ)) + 1))) := by
    refine lt_of_lt_of_le ?_ (mono a b c 0 k (by omega))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    positivity
  have h2 : (∑ i ∈ Finset.range (k + 1), (1 / ((b : ℚ) ^ i * (1) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((b : ℚ) ^ i * ((a : ℚ) * (c : ℚ)) + 1))) < 2 :=
    lt_trans (tail a b c (by omega) (by omega) (by omega) (by omega) 3 k hk)
      (lt_of_le_of_lt (antiU a b c 3 5 7 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) 3)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have hne := c1 a b c ha hb hc ma (by omega) mb kb (by omega) mc kc (by omega) (by omega) k hk
  rw [hz] at h0 h2 hne
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne (by norm_num)
  omega

end OMA315770kB

namespace OMA315770kC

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

theorem tail (a b c : ℕ) (oa : 1 ≤ a) (ob : 1 ≤ b) (oc : 1 ≤ c) (hR : 3 ≤ a) (K k : ℕ) (h : K ≤ k) :
    (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ) * (c : ℚ)) + 1))) < ((∑ i ∈ Finset.range (K + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ) * (c : ℚ)) + 1))) + (1 / (2 * (a : ℚ) ^ K * (1)) + 1 / (2 * (a : ℚ) ^ K * ((b : ℚ))) + 1 / (2 * (a : ℚ) ^ K * ((c : ℚ))) + 1 / (2 * (a : ℚ) ^ K * ((b : ℚ) * (c : ℚ))))) := by
  have hr : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast hR
  have pa : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have pb : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  have pc : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (by omega : 0 < c)
  simp only [Finset.sum_add_distrib]
  have g0 := geo (1) (a : ℚ) one_pos hr K k h
  have g1 := geo ((b : ℚ)) (a : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have g2 := geo ((c : ℚ)) (a : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have g3 := geo ((b : ℚ) * (c : ℚ)) (a : ℚ) (by apply_rules [mul_pos] <;> first | assumption | norm_num) hr K k h
  have hp1 : (0 : ℚ) < 1 / (2 * (a : ℚ) ^ k * (1)) := by
    have := pow_pos pa k
    apply one_div_pos.mpr
    nlinarith
  have hp : (0 : ℚ) ≤ 1 / (2 * (a : ℚ) ^ k * ((b : ℚ))) + 1 / (2 * (a : ℚ) ^ k * ((c : ℚ))) + 1 / (2 * (a : ℚ) ^ k * ((b : ℚ) * (c : ℚ))) := by positivity
  linarith

theorem mono (a b c : ℕ) (K k : ℕ) (h : K ≤ k) : (∑ i ∈ Finset.range (K + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ) * (c : ℚ)) + 1))) ≤ (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ) * (c : ℚ)) + 1))) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)

theorem antiS (a b c a' b' c' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (k : ℕ) : (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ) * (c : ℚ)) + 1))) ≤ (∑ i ∈ Finset.range (k + 1), (1 / ((a' : ℚ) ^ i * (1) + 1) + 1 / ((a' : ℚ) ^ i * ((b' : ℚ)) + 1) + 1 / ((a' : ℚ) ^ i * ((c' : ℚ)) + 1) + 1 / ((a' : ℚ) ^ i * ((b' : ℚ) * (c' : ℚ)) + 1))) := by
  gcongr

theorem antiU (a b c a' b' c' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (pa' : 0 < a') (pb' : 0 < b') (pc' : 0 < c') (K : ℕ) : ((∑ i ∈ Finset.range (K + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ) * (c : ℚ)) + 1))) + (1 / (2 * (a : ℚ) ^ K * (1)) + 1 / (2 * (a : ℚ) ^ K * ((b : ℚ))) + 1 / (2 * (a : ℚ) ^ K * ((c : ℚ))) + 1 / (2 * (a : ℚ) ^ K * ((b : ℚ) * (c : ℚ))))) ≤ ((∑ i ∈ Finset.range (K + 1), (1 / ((a' : ℚ) ^ i * (1) + 1) + 1 / ((a' : ℚ) ^ i * ((b' : ℚ)) + 1) + 1 / ((a' : ℚ) ^ i * ((c' : ℚ)) + 1) + 1 / ((a' : ℚ) ^ i * ((b' : ℚ) * (c' : ℚ)) + 1))) + (1 / (2 * (a' : ℚ) ^ K * (1)) + 1 / (2 * (a' : ℚ) ^ K * ((b' : ℚ))) + 1 / (2 * (a' : ℚ) ^ K * ((c' : ℚ))) + 1 / (2 * (a' : ℚ) ^ K * ((b' : ℚ) * (c' : ℚ))))) := by
  have qa : (0 : ℚ) < (a' : ℚ) := by exact_mod_cast pa'
  have qb : (0 : ℚ) < (b' : ℚ) := by exact_mod_cast pb'
  have qc : (0 : ℚ) < (c' : ℚ) := by exact_mod_cast pc'
  gcongr
  all_goals (apply_rules [mul_pos, pow_pos] <;> first | assumption | norm_num)

theorem P3_6 (v : ℕ) (hv : v.Prime) (h1 : 3 ≤ v) (h2 : v < 6) : v = 3 ∨ v = 5 := by
  have key : ∀ w, 3 ≤ w → w < 6 → w.Prime → w = 3 ∨ w = 5 := by decide +kernel
  exact key v h1 h2 hv

theorem P4_31 (v : ℕ) (hv : v.Prime) (h1 : 4 ≤ v) (h2 : v < 31) : v = 5 ∨ v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 := by
  have key : ∀ w, 4 ≤ w → w < 31 → w.Prime → w = 5 ∨ w = 7 ∨ w = 11 ∨ w = 13 ∨ w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 := by decide +kernel
  exact key v h1 h2 hv

theorem P6_8 (v : ℕ) (hv : v.Prime) (h1 : 6 ≤ v) (h2 : v < 8) : v = 7 := by
  have key : ∀ w, 6 ≤ w → w < 8 → w.Prime → w = 7 := by decide +kernel
  exact key v h1 h2 hv

theorem P8_11 (v : ℕ) (hv : v.Prime) (h1 : 8 ≤ v) (h2 : v < 11) : False := by
  have key : ∀ w, 8 ≤ w → w < 11 → w.Prime → False := by decide +kernel
  exact key v h1 h2 hv

theorem P14_244 (v : ℕ) (hv : v.Prime) (h1 : 14 ≤ v) (h2 : v < 244) : v = 17 ∨ v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 ∨ v = 149 ∨ v = 151 ∨ v = 157 ∨ v = 163 ∨ v = 167 ∨ v = 173 ∨ v = 179 ∨ v = 181 ∨ v = 191 ∨ v = 193 ∨ v = 197 ∨ v = 199 ∨ v = 211 ∨ v = 223 ∨ v = 227 ∨ v = 229 ∨ v = 233 ∨ v = 239 ∨ v = 241 := by
  have key : ∀ w, 14 ≤ w → w < 244 → w.Prime → w = 17 ∨ w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 ∨ w = 149 ∨ w = 151 ∨ w = 157 ∨ w = 163 ∨ w = 167 ∨ w = 173 ∨ w = 179 ∨ w = 181 ∨ w = 191 ∨ w = 193 ∨ w = 197 ∨ w = 199 ∨ w = 211 ∨ w = 223 ∨ w = 227 ∨ w = 229 ∨ w = 233 ∨ w = 239 ∨ w = 241 := by decide +kernel
  exact key v h1 h2 hv

theorem P18_141 (v : ℕ) (hv : v.Prime) (h1 : 18 ≤ v) (h2 : v < 141) : v = 19 ∨ v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 ∨ v = 83 ∨ v = 89 ∨ v = 97 ∨ v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 ∨ v = 131 ∨ v = 137 ∨ v = 139 := by
  have key : ∀ w, 18 ≤ w → w < 141 → w.Prime → w = 19 ∨ w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 ∨ w = 83 ∨ w = 89 ∨ w = 97 ∨ w = 101 ∨ w = 103 ∨ w = 107 ∨ w = 109 ∨ w = 113 ∨ w = 127 ∨ w = 131 ∨ w = 137 ∨ w = 139 := by decide +kernel
  exact key v h1 h2 hv

theorem P20_80 (v : ℕ) (hv : v.Prime) (h1 : 20 ≤ v) (h2 : v < 80) : v = 23 ∨ v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 ∨ v = 53 ∨ v = 59 ∨ v = 61 ∨ v = 67 ∨ v = 71 ∨ v = 73 ∨ v = 79 := by
  have key : ∀ w, 20 ≤ w → w < 80 → w.Prime → w = 23 ∨ w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 61 ∨ w = 67 ∨ w = 71 ∨ w = 73 ∨ w = 79 := by decide +kernel
  exact key v h1 h2 hv

theorem P24_48 (v : ℕ) (hv : v.Prime) (h1 : 24 ≤ v) (h2 : v < 48) : v = 29 ∨ v = 31 ∨ v = 37 ∨ v = 41 ∨ v = 43 ∨ v = 47 := by
  have key : ∀ w, 24 ≤ w → w < 48 → w.Prime → w = 29 ∨ w = 31 ∨ w = 37 ∨ w = 41 ∨ w = 43 ∨ w = 47 := by decide +kernel
  exact key v h1 h2 hv

theorem P30_34 (v : ℕ) (hv : v.Prime) (h1 : 30 ≤ v) (h2 : v < 34) : v = 31 := by
  have key : ∀ w, 30 ≤ w → w < 34 → w.Prime → w = 31 := by decide +kernel
  exact key v h1 h2 hv

theorem c1 (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ma : a % 2 = 1) (ka : 3 ≤ a) (mb : b % 2 = 1) (kb : a < b) (dab : a ≠ b) (mc : c % 2 = 1) (kc : b < c) (dac : a ≠ c) (dbc : b ≠ c) (k : ℕ) (hk : 3 ≤ k) :
    (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ) * (c : ℚ)) + 1))) ≠ 1 := by
  rcases le_or_gt 6 a with h | h
  · exact ne_of_lt (lt_trans (tail a b c (by omega) (by omega) (by omega) (by omega) 3 k hk)
      (lt_of_le_of_lt (antiU a b c 6 8 10 h (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) 3)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
  · rcases P3_6 a ha (by omega) h with rfl | rfl
    · rcases le_or_gt 31 b with h | h
      · exact ne_of_lt (lt_trans (tail 3 b c (by omega) (by omega) (by omega) (by omega) 3 k hk)
          (lt_of_le_of_lt (antiU 3 b c 3 31 33 le_rfl h (by omega) (by norm_num) (by norm_num) (by norm_num) 3)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
      · rcases P4_31 b hb (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((5 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((5 : ℚ) * (c : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            have hp : (0 : ℚ) ≤ 1 / ((3 : ℚ) ^ 0 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 1 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 2 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 3 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 0 * ((5 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 1 * ((5 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 2 * ((5 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 3 * ((5 : ℚ) * (c : ℚ)) + 1) := by positivity
            norm_num at hp ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 3 5 c 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((7 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((7 : ℚ) * (c : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            have hp : (0 : ℚ) ≤ 1 / ((3 : ℚ) ^ 0 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 1 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 2 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 3 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 0 * ((7 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 1 * ((7 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 2 * ((7 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 3 * ((7 : ℚ) * (c : ℚ)) + 1) := by positivity
            norm_num at hp ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 3 7 c 3 k hk))
        · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((11 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((11 : ℚ) * (c : ℚ)) + 1))) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            have hp : (0 : ℚ) ≤ 1 / ((3 : ℚ) ^ 0 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 1 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 2 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 3 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 0 * ((11 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 1 * ((11 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 2 * ((11 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 3 * ((11 : ℚ) * (c : ℚ)) + 1) := by positivity
            norm_num at hp ⊢ <;> linarith
          exact ne_of_gt (lt_of_lt_of_le hl (mono 3 11 c 3 k hk))
        · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
          · obtain rfl : k = 3 := by omega
            rcases le_or_gt 244 c with h | h
            · exact ne_of_lt (lt_of_le_of_lt (antiS 3 13 c 3 13 244 le_rfl le_rfl h 3)
                (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
            · rcases P14_244 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (17 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (19 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (23 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((29 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (29 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((31 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (31 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((37 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (37 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((41 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (41 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((43 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (43 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((47 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (47 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((53 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (53 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((59 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (59 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((61 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (61 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((67 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (67 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((71 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (71 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((73 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (73 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((79 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (79 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((83 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (83 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((89 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (89 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((97 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (97 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((101 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (101 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((103 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (103 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((107 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (107 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((109 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (109 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((113 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (113 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((127 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (127 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((131 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (131 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((137 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (137 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((139 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (139 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((149 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (149 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((151 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (151 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((157 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (157 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((163 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (163 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((167 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (167 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((173 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (173 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((179 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (179 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((181 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (181 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((191 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (191 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((193 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (193 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((197 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (197 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((199 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (199 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((211 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (211 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((223 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (223 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((227 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (227 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((229 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (229 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((233 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (233 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((239 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (239 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
              · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((241 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (241 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt hl
          · clear hk
            have hk : 4 ≤ k := hk'
            have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((13 : ℚ) * (c : ℚ)) + 1))) := by
              simp only [Finset.sum_range_succ, Finset.sum_range_zero]
              have hp : (0 : ℚ) ≤ 1 / ((3 : ℚ) ^ 0 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 1 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 2 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 3 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 4 * ((c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 0 * ((13 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 1 * ((13 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 2 * ((13 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 3 * ((13 : ℚ) * (c : ℚ)) + 1) + 1 / ((3 : ℚ) ^ 4 * ((13 : ℚ) * (c : ℚ)) + 1) := by positivity
              norm_num at hp ⊢ <;> linarith
            exact ne_of_gt (lt_of_lt_of_le hl (mono 3 13 c 4 k hk))
        · rcases le_or_gt 141 c with h | h
          · exact ne_of_lt (lt_trans (tail 3 17 c (by omega) (by omega) (by omega) (by omega) 3 k hk)
              (lt_of_le_of_lt (antiU 3 17 c 3 17 141 le_rfl le_rfl h (by norm_num) (by norm_num) (by norm_num) 3)
                (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
          · rcases P18_141 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (19 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 19 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (23 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 23 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((29 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (29 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 29 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((31 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (31 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 31 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((37 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (37 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 37 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((41 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (41 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 41 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((43 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (43 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 43 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((47 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (47 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 47 3 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 53 3 17 53 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((53 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (53 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 53 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 59 3 17 59 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((59 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (59 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 59 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 61 3 17 61 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((61 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (61 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 61 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 67 3 17 67 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((67 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (67 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 67 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 71 3 17 71 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((71 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (71 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 71 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 73 3 17 73 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((73 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (73 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 73 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 79 3 17 79 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((79 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (79 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 79 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 83 3 17 83 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((83 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (83 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 83 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 89 3 17 89 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 89 3 17 89 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((89 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (89 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 89 5 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 97 3 17 97 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 97 3 17 97 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((97 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (97 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 97 5 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 101 3 17 101 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 101 3 17 101 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((101 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (101 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 101 5 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 103 3 17 103 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 103 3 17 103 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((103 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (103 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 103 5 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 107 3 17 107 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 107 3 17 107 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((107 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (107 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 107 5 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 109 3 17 109 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 109 3 17 109 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((109 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (109 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 109 5 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 113 3 17 113 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 113 3 17 113 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((113 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (113 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 113 5 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 127 3 17 127 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 127 3 17 127 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  rcases Nat.lt_or_ge k (5 + 1) with hk' | hk'
                  · obtain rfl : k = 5 := by omega
                    exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 127 3 17 127 le_rfl le_rfl le_rfl 5)
                      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                  · clear hk
                    have hk : 6 ≤ k := hk'
                    have hl : (1 : ℚ) < (∑ i ∈ Finset.range (6 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((127 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (127 : ℚ)) + 1))) := by
                      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                      norm_num at ⊢ <;> linarith
                    exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 127 6 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 131 3 17 131 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 131 3 17 131 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  rcases Nat.lt_or_ge k (5 + 1) with hk' | hk'
                  · obtain rfl : k = 5 := by omega
                    exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 131 3 17 131 le_rfl le_rfl le_rfl 5)
                      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                  · clear hk
                    have hk : 6 ≤ k := hk'
                    rcases Nat.lt_or_ge k (6 + 1) with hk' | hk'
                    · obtain rfl : k = 6 := by omega
                      exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 131 3 17 131 le_rfl le_rfl le_rfl 6)
                        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                    · clear hk
                      have hk : 7 ≤ k := hk'
                      have hl : (1 : ℚ) < (∑ i ∈ Finset.range (7 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((131 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (131 : ℚ)) + 1))) := by
                        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                        norm_num at ⊢ <;> linarith
                      exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 131 7 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 137 3 17 137 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 137 3 17 137 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  rcases Nat.lt_or_ge k (5 + 1) with hk' | hk'
                  · obtain rfl : k = 5 := by omega
                    exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 137 3 17 137 le_rfl le_rfl le_rfl 5)
                      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                  · clear hk
                    have hk : 6 ≤ k := hk'
                    rcases Nat.lt_or_ge k (6 + 1) with hk' | hk'
                    · obtain rfl : k = 6 := by omega
                      exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 137 3 17 137 le_rfl le_rfl le_rfl 6)
                        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                    · clear hk
                      have hk : 7 ≤ k := hk'
                      rcases Nat.lt_or_ge k (7 + 1) with hk' | hk'
                      · obtain rfl : k = 7 := by omega
                        exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 137 3 17 137 le_rfl le_rfl le_rfl 7)
                          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                      · clear hk
                        have hk : 8 ≤ k := hk'
                        have hl : (1 : ℚ) < (∑ i ∈ Finset.range (8 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((137 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((17 : ℚ) * (137 : ℚ)) + 1))) := by
                          simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                          norm_num at ⊢ <;> linarith
                        exact ne_of_gt (lt_of_lt_of_le hl (mono 3 17 137 8 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 17 139 3 17 139 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                exact ne_of_lt (lt_trans (tail 3 17 139 (by omega) (by omega) (by omega) (by omega) 4 k hk)
                  (lt_of_le_of_lt (antiU 3 17 139 3 17 139 le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
        · rcases le_or_gt 80 c with h | h
          · exact ne_of_lt (lt_trans (tail 3 19 c (by omega) (by omega) (by omega) (by omega) 3 k hk)
              (lt_of_le_of_lt (antiU 3 19 c 3 19 80 le_rfl le_rfl h (by norm_num) (by norm_num) (by norm_num) 3)
                (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
          · rcases P20_80 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (23 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 23 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((29 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (29 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 29 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((31 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (31 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 31 3 k hk))
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((37 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (37 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 37 3 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 41 3 19 41 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((41 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (41 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 41 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 43 3 19 43 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((43 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (43 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 43 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 47 3 19 47 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((47 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (47 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 47 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 53 3 19 53 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((53 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (53 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 53 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 59 3 19 59 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 59 3 19 59 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((59 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (59 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 59 5 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 61 3 19 61 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 61 3 19 61 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((61 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (61 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 61 5 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 67 3 19 67 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 67 3 19 67 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((67 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (67 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 67 5 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 71 3 19 71 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 71 3 19 71 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  rcases Nat.lt_or_ge k (5 + 1) with hk' | hk'
                  · obtain rfl : k = 5 := by omega
                    exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 71 3 19 71 le_rfl le_rfl le_rfl 5)
                      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                  · clear hk
                    have hk : 6 ≤ k := hk'
                    have hl : (1 : ℚ) < (∑ i ∈ Finset.range (6 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((71 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (71 : ℚ)) + 1))) := by
                      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                      norm_num at ⊢ <;> linarith
                    exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 71 6 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 73 3 19 73 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 73 3 19 73 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  rcases Nat.lt_or_ge k (5 + 1) with hk' | hk'
                  · obtain rfl : k = 5 := by omega
                    exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 73 3 19 73 le_rfl le_rfl le_rfl 5)
                      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                  · clear hk
                    have hk : 6 ≤ k := hk'
                    have hl : (1 : ℚ) < (∑ i ∈ Finset.range (6 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((73 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((19 : ℚ) * (73 : ℚ)) + 1))) := by
                      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                      norm_num at ⊢ <;> linarith
                    exact ne_of_gt (lt_of_lt_of_le hl (mono 3 19 73 6 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 19 79 3 19 79 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                exact ne_of_lt (lt_trans (tail 3 19 79 (by omega) (by omega) (by omega) (by omega) 4 k hk)
                  (lt_of_le_of_lt (antiU 3 19 79 3 19 79 le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
        · rcases le_or_gt 48 c with h | h
          · exact ne_of_lt (lt_trans (tail 3 23 c (by omega) (by omega) (by omega) (by omega) 3 k hk)
              (lt_of_le_of_lt (antiU 3 23 c 3 23 48 le_rfl le_rfl h (by norm_num) (by norm_num) (by norm_num) 3)
                (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
          · rcases P24_48 c hc (by omega) h with rfl | rfl | rfl | rfl | rfl | rfl
            · have hl : (1 : ℚ) < (∑ i ∈ Finset.range (3 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((29 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ) * (29 : ℚ)) + 1))) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                norm_num at ⊢ <;> linarith
              exact ne_of_gt (lt_of_lt_of_le hl (mono 3 23 29 3 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 23 31 3 23 31 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((31 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ) * (31 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 23 31 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 23 37 3 23 37 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                have hl : (1 : ℚ) < (∑ i ∈ Finset.range (4 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((37 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ) * (37 : ℚ)) + 1))) := by
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num at ⊢ <;> linarith
                exact ne_of_gt (lt_of_lt_of_le hl (mono 3 23 37 4 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 23 41 3 23 41 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 23 41 3 23 41 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((41 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ) * (41 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 23 41 5 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 23 43 3 23 43 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 23 43 3 23 43 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((43 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ) * (43 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 23 43 5 k hk))
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 23 47 3 23 47 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 23 47 3 23 47 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  rcases Nat.lt_or_ge k (5 + 1) with hk' | hk'
                  · obtain rfl : k = 5 := by omega
                    exact ne_of_lt (lt_of_le_of_lt (antiS 3 23 47 3 23 47 le_rfl le_rfl le_rfl 5)
                      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                  · clear hk
                    have hk : 6 ≤ k := hk'
                    rcases Nat.lt_or_ge k (6 + 1) with hk' | hk'
                    · obtain rfl : k = 6 := by omega
                      exact ne_of_lt (lt_of_le_of_lt (antiS 3 23 47 3 23 47 le_rfl le_rfl le_rfl 6)
                        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                    · clear hk
                      have hk : 7 ≤ k := hk'
                      rcases Nat.lt_or_ge k (7 + 1) with hk' | hk'
                      · obtain rfl : k = 7 := by omega
                        exact ne_of_lt (lt_of_le_of_lt (antiS 3 23 47 3 23 47 le_rfl le_rfl le_rfl 7)
                          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                      · clear hk
                        have hk : 8 ≤ k := hk'
                        rcases Nat.lt_or_ge k (8 + 1) with hk' | hk'
                        · obtain rfl : k = 8 := by omega
                          exact ne_of_lt (lt_of_le_of_lt (antiS 3 23 47 3 23 47 le_rfl le_rfl le_rfl 8)
                            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                        · clear hk
                          have hk : 9 ≤ k := hk'
                          have hl : (1 : ℚ) < (∑ i ∈ Finset.range (9 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((47 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((23 : ℚ) * (47 : ℚ)) + 1))) := by
                            simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                            norm_num at ⊢ <;> linarith
                          exact ne_of_gt (lt_of_lt_of_le hl (mono 3 23 47 9 k hk))
        · rcases le_or_gt 34 c with h | h
          · exact ne_of_lt (lt_trans (tail 3 29 c (by omega) (by omega) (by omega) (by omega) 3 k hk)
              (lt_of_le_of_lt (antiU 3 29 c 3 29 34 le_rfl le_rfl h (by norm_num) (by norm_num) (by norm_num) 3)
                (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
          · rcases P30_34 c hc (by omega) h with rfl
            · rcases Nat.lt_or_ge k (3 + 1) with hk' | hk'
              · obtain rfl : k = 3 := by omega
                exact ne_of_lt (lt_of_le_of_lt (antiS 3 29 31 3 29 31 le_rfl le_rfl le_rfl 3)
                  (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
              · clear hk
                have hk : 4 ≤ k := hk'
                rcases Nat.lt_or_ge k (4 + 1) with hk' | hk'
                · obtain rfl : k = 4 := by omega
                  exact ne_of_lt (lt_of_le_of_lt (antiS 3 29 31 3 29 31 le_rfl le_rfl le_rfl 4)
                    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
                · clear hk
                  have hk : 5 ≤ k := hk'
                  have hl : (1 : ℚ) < (∑ i ∈ Finset.range (5 + 1), (1 / ((3 : ℚ) ^ i * (1) + 1) + 1 / ((3 : ℚ) ^ i * ((29 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((31 : ℚ)) + 1) + 1 / ((3 : ℚ) ^ i * ((29 : ℚ) * (31 : ℚ)) + 1))) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num at ⊢ <;> linarith
                  exact ne_of_gt (lt_of_lt_of_le hl (mono 3 29 31 5 k hk))
    · rcases le_or_gt 8 b with h | h
      · exact ne_of_lt (lt_trans (tail 5 b c (by omega) (by omega) (by omega) (by omega) 3 k hk)
          (lt_of_le_of_lt (antiU 5 b c 5 8 10 le_rfl h (by omega) (by norm_num) (by norm_num) (by norm_num) 3)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
      · rcases P6_8 b hb (by omega) h with rfl
        · rcases le_or_gt 11 c with h | h
          · exact ne_of_lt (lt_trans (tail 5 7 c (by omega) (by omega) (by omega) (by omega) 3 k hk)
              (lt_of_le_of_lt (antiU 5 7 c 5 7 11 le_rfl le_rfl h (by norm_num) (by norm_num) (by norm_num) 3)
                (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)))
          · exact (P8_11 c hc (by omega) h).elim

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (a b c k : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (kb : a < b) (kc : b < c) :
    ∑ d ∈ ((a ^ k * b * c : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ) * (c : ℚ)) + 1))) := by
  rw [show a ^ k * b * c = (b * c) * a ^ k by ring]
  rw [sum_div_mul (Nat.Coprime.pow_right k (Nat.Coprime.mul ((Nat.coprime_primes hb ha).2 (by omega)) ((Nat.coprime_primes hc ha).2 (by omega)))), Nat.divisors_prime_pow ha k]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_div_mul ((Nat.coprime_primes hb hc).2 (by omega))]
  rw [hb.divisors, hc.divisors]
  simp only [Finset.sum_pair (show (1 : ℕ) ≠ b by omega), Finset.sum_pair (show (1 : ℕ) ≠ c by omega)]
  push_cast
  ring

theorem pat (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ta : 2 < a) (tb : 2 < b) (tc : 2 < c) (kb : a < b) (kc : b < c) (k : ℕ) (hk : 3 ≤ k) (z : ℤ) :
    ∑ d ∈ ((a ^ k * b * c : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  rw [sum_eq a b c k ha hb hc ta tb tc kb kc] at hz
  have ma : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have mb : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have mc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have h0 : (0 : ℚ) < (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ) * (c : ℚ)) + 1))) := by
    refine lt_of_lt_of_le ?_ (mono a b c 0 k (by omega))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    positivity
  have h2 : (∑ i ∈ Finset.range (k + 1), (1 / ((a : ℚ) ^ i * (1) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((c : ℚ)) + 1) + 1 / ((a : ℚ) ^ i * ((b : ℚ) * (c : ℚ)) + 1))) < 2 :=
    lt_trans (tail a b c (by omega) (by omega) (by omega) (by omega) 3 k hk)
      (lt_of_le_of_lt (antiU a b c 3 5 7 (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) 3)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have hne := c1 a b c ha hb hc ma (by omega) mb kb (by omega) mc kc (by omega) (by omega) k hk
  rw [hz] at h0 h2 hne
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz2 : z < 2 := by exact_mod_cast h2
  have e1 : z ≠ 1 := by
    rintro rfl
    exact hne (by norm_num)
  omega

end OMA315770kC

namespace OMA.R_mo_315770_R1_H2_R1_H2_R1_H1_R1

-- Exactly three distinct primes, outside the families proved in main.
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ≤ n.primeFactors.card →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 2 * p * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ n = 4 * p * q) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ n = 2 * p * q * r) →
    (¬ ∃ k q e : ℕ, k ∣ n ∧ q.Prime ∧ 0 < e ∧ q ^ e ∣ n / k + 1 ∧ k ≤ q ^ e ∧
      n < (q ^ e + k) * (q ^ e - 1)) →
    Odd n →
    (¬ ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ r < s ∧
      n = p * q * r * s) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ 2 < r ∧ p ≠ r ∧ q ≠ r ∧
      n = p * q * r ^ 2) →
    (¬ ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧
      (n = a * b ^ 2 * c ^ 2 ∨ n = a ^ 2 * b * c ^ 2 ∨ n = a ^ 2 * b ^ 2 * c)) →
    (¬ ∃ a b c e : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ e.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ c < e ∧
      (n = a ^ 2 * b * c * e ∨ n = a * b ^ 2 * c * e ∨ n = a * b * c ^ 2 * e ∨ n = a * b * c * e ^ 2)) →
    (¬ ∃ a b c k : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ 3 ≤ k ∧
      (n = a * b * c ^ k ∨ n = a * b ^ k * c ∨ n = a ^ k * b * c)) →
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
    Odd n →
    (¬ ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧ r < s ∧
      n = p * q * r * s) →
    (¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ 2 < r ∧ p ≠ r ∧ q ≠ r ∧
      n = p * q * r ^ 2) →
    (¬ ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧
      (n = a * b ^ 2 * c ^ 2 ∨ n = a ^ 2 * b * c ^ 2 ∨ n = a ^ 2 * b ^ 2 * c)) →
    (¬ ∃ a b c e : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ e.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ c < e ∧
      (n = a ^ 2 * b * c * e ∨ n = a * b ^ 2 * c * e ∨ n = a * b * c ^ 2 * e ∨ n = a * b * c * e ^ 2)) →
    (¬ ∃ a b c k : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ 3 ≤ k ∧
      (n = a * b * c ^ k ∨ n = a * b ^ k * c ∨ n = a ^ k * b * c)) →
    4 ≤ n.primeFactors.card →
    ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

theorem main : H1 → H2 → OMA.R_mo_315770_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 z
  by_cases kf : ∃ a b c k : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 2 < a ∧ a < b ∧ b < c ∧ 3 ≤ k ∧
      (n = a * b * c ^ k ∨ n = a * b ^ k * c ∨ n = a ^ k * b * c)
  · obtain ⟨a, b, c, k, ha, hb, hc, ta, kb, kc, hk, h | h | h⟩ := kf
    · subst h
      exact OMA315770kA.pat a b c ha hb hc ta (by omega) (by omega) kb kc k hk z
    · subst h
      exact OMA315770kB.pat a b c ha hb hc ta (by omega) (by omega) kb kc k hk z
    · subst h
      exact OMA315770kC.pat a b c ha hb hc ta (by omega) (by omega) kb kc k hk z
  rcases (by omega : n.primeFactors.card = 3 ∨ 4 ≤ n.primeFactors.card) with h3 | h4
  · exact h1 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 kf h3 z
  · exact h2 n hn hcard x0 x1 x2 x3 x4 x5 x6 x7 x8 kf h4 z

end OMA.R_mo_315770_R1_H2_R1_H2_R1_H1_R1
