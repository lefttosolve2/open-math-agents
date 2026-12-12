import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/- The dyadic sum obeys an exact halving recurrence. After the first
sixteen columns, only a one-scale prime-count discrepancy is needed.
The two analytic inputs below are restrictions of Dusart, Estimates
of some functions over primes without R.H., arXiv:1002.0442,
Theorem 6.9 (6.6), valid from 60184 and 5393 respectively. -/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1_H1_R1

open Finset

-- Finite table: only even endpoints, with prime counts through 131070.
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < 65536 →
    (∑ j ∈ range 16, ((m / 2 ^ j).primeCounting - 1)) + 1 ≤
      (2 * m).primeCounting + (12 * m / (m.log2 + 2) ^ 2 - 4)

def H2 : Prop :=
  ∀ n : ℕ, 65536 ≤ n → (n.primeCounting : ℝ) ≤ n / (Real.log n - 1.1)

def H3 : Prop :=
  ∀ n : ℕ, 131072 ≤ n → (n : ℝ) / (Real.log n - 1) ≤ n.primeCounting

lemma log_ratio (k t : ℝ) (hk : 16 ≤ k) (ht : k * Real.log 2 ≤ t) :
    2 * (1 / (t - 1.1) - 1 / (Real.log 2 + t - 1)) * (k + 2) ^ 2 ≤ 5 := by
  have hl : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 ≤ (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have ht' : 0.693 * k ≤ t := by nlinarith
  have ha : 0 < t - 1.1 := by linarith
  have hb : 0 < Real.log 2 + t - 1 := by linarith
  have hd : (0.693*k - 1.1) * (0.693*k - 0.307) ≤ (t - 1.1) * (Real.log 2 + t - 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) ha.le
  rw [div_sub_div _ _ ha.ne' hb.ne', ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos ha hb)]
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (k + 2)), sq_nonneg (k - 16)]

lemma doubling (upper : H2) (lower : H3) (m : ℕ) (hm : 65536 ≤ m) :
    (2 * m.primeCounting - (2 * m).primeCounting) * (m.log2 + 2) ^ 2 ≤ 5 * m := by
  have hne : m ≠ 0 := by omega
  have hk : 16 ≤ m.log2 := (Nat.le_log2 hne).mpr hm
  have hpow : (2 : ℝ) ^ m.log2 ≤ m := by
    exact_mod_cast (show 2 ^ m.log2 ≤ m from (Nat.le_log2 hne).mp le_rfl)
  have ht := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at ht
  have hr := log_ratio m.log2 (Real.log m) (by exact_mod_cast hk) ht
  have low := lower (2*m) (by omega)
  push_cast at low
  rw [Real.log_mul (by norm_num) (by positivity)] at low
  have diff : 2 * (m.primeCounting : ℝ) - (2*m).primeCounting ≤
      (m : ℝ) * (2 * (1 / (Real.log m - 1.1) - 1 / (Real.log 2 + Real.log m - 1))) := by
    simp only [div_eq_mul_inv] at low ⊢
    have up := upper m hm
    rw [div_eq_mul_inv] at up
    linarith
  by_cases h : (2*m).primeCounting ≤ 2 * m.primeCounting
  · have hreal : (2 * (m.primeCounting : ℝ) - (2*m).primeCounting) * ((m.log2 : ℝ) + 2)^2 ≤
        5 * (m : ℝ) := by
      apply (mul_le_mul_of_nonneg_right diff (sq_nonneg _)).trans
      rw [mul_assoc, mul_comm (5 : ℝ)]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast [Nat.cast_sub h]
    exact hreal
  · rw [Nat.sub_eq_zero_of_le (by omega : 2 * m.primeCounting ≤ (2*m).primeCounting)]
    simp

lemma odd_count (n : ℕ) : (n.primesLE.erase 2).card = n.primeCounting - 1 := by
  by_cases hn : 2 ≤ n
  · rw [card_erase_of_mem (Nat.mem_primesLE.mpr ⟨hn, Nat.prime_two⟩),
      Nat.primesLE_card_eq_primeCounting]
  have h := Nat.primeCounting_eq_zero_iff.mpr (show n ≤ 1 by omega)
  have he := card_eq_zero.mp ((Nat.primesLE_card_eq_primeCounting n).trans h)
  simp [he, h]

lemma columns (N K : ℕ) (hk : N / 2 < 2 ^ K) :
    (∑ k ∈ Icc 1 N, ((N / 2 ^ k).primesLE.erase 2).card) =
      ∑ j ∈ range K, ((N / 2 / 2 ^ j).primeCounting - 1) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp_rw [odd_count, pow_add, pow_one, ← Nat.div_div_eq_div_mul]
  have truncate : ∀ t : ℕ, t ≤ N + K → N / 2 < 2 ^ t →
      (∑ j ∈ range t, ((N / 2 / 2 ^ j).primeCounting - 1)) =
      ∑ j ∈ range (N + K), ((N / 2 / 2 ^ j).primeCounting - 1) := by
    intro t ht h
    apply sum_subset (range_mono ht)
    intro j _ hj
    have hle : t ≤ j := le_of_not_gt (fun hlt => hj (mem_range.mpr hlt))
    rw [Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hle)),
      Nat.primeCounting_zero]
    rfl
  exact (truncate N (by omega) ((Nat.div_le_self N 2).trans_lt N.lt_two_pow_self)).trans
    (truncate K (by omega) hk).symm

lemma halve (N : ℕ) :
    (∑ k ∈ Icc 1 N, ((N / 2 ^ k).primesLE.erase 2).card) =
    (∑ k ∈ Icc 1 (N / 2), ((N / 2 / 2 ^ k).primesLE.erase 2).card) +
      ((N / 2).primeCounting - 1) := by
  rw [columns N (N + 1) ((Nat.div_le_self N 2).trans_lt
      (N.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ N)))),
    columns (N / 2) N ((Nat.div_le_self _ 2).trans_lt
      ((Nat.div_le_self N 2).trans_lt N.lt_two_pow_self)), sum_range_succ']
  simp_rw [pow_succ', ← Nat.div_div_eq_div_mul, pow_zero, Nat.div_one]

lemma log_half (N : ℕ) (h : 2 ≤ N) : N.log2 = (N / 2).log2 + 1 := by
  have hpos : 1 ≤ N.log2 := (Nat.le_log2 (by omega : N ≠ 0)).mpr (by simpa using h)
  rw [Nat.log2_eq_log_two] at hpos
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base]
  omega

lemma slack_positive (m : ℕ) (hm : 8192 ≤ m) :
    4 ≤ 6 * m / (m.log2 + 1) ^ 2 := by
  have hi : 13 ≤ m.log2 := (Nat.le_log2 (by omega : m ≠ 0)).mpr hm
  have aux : ∀ i : ℕ, 13 ≤ i → 4 * (i + 1) ^ 2 ≤ 6 * 2 ^ i := by
    intro i h
    induction i, h using Nat.le_induction with
    | base => norm_num
    | succ i hi ih =>
      rw [pow_succ 2 i]
      nlinarith
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  exact (aux _ hi).trans (Nat.mul_le_mul_left _ ((Nat.le_log2 (by omega : m ≠ 0)).mp le_rfl))

-- The previous budget costs at most 7m in the new denominator;
-- the doubling discrepancy costs at most 5m. The new numerator is 12m.
lemma budget (m : ℕ) (hm : 65536 ≤ m) (upper : H2) (lower : H3) :
    6 * m / (m.log2 + 1) ^ 2 + (2 * m.primeCounting - (2 * m).primeCounting) ≤
      12 * m / (m.log2 + 2) ^ 2 := by
  have hi : 13 ≤ m.log2 := (Nat.le_log2 (by omega : m ≠ 0)).mpr (by norm_num; omega)
  have hc : 6 * (m.log2 + 2) ^ 2 ≤ 7 * (m.log2 + 1) ^ 2 := by nlinarith
  let c := 6 * m / (m.log2 + 1) ^ 2
  have hprev : c * (m.log2 + 2) ^ 2 ≤ 7 * m := by
    have hb : c * (m.log2 + 1) ^ 2 ≤ 6 * m := Nat.div_mul_le_self _ _
    nlinarith [Nat.mul_le_mul_left c hc]
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [add_mul]
  have := doubling upper lower m hm
  dsimp [c] at hprev
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1.H1 := by
  intro table upper lower N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    let m := N / 2
    have hm : 1 ≤ m := by dsimp [m]; omega
    have h2m : 2 * m ≤ N := by dsimp [m]; omega
    have hpi := Nat.monotone_primeCounting h2m
    rw [log_half N hN, Nat.add_assoc]
    have ht : 12 * m / (m.log2 + 2) ^ 2 ≤ 6 * N / (m.log2 + 2) ^ 2 :=
      Nat.div_le_div_right (by omega)
    by_cases small : m < 65536
    · rw [columns N 16 small]
      have := table m hm small
      change (∑ j ∈ range 16, ((m / 2 ^ j).primeCounting - 1)) + 1 ≤
        N.primeCounting + (6 * N / (m.log2 + 2) ^ 2 - 4)
      omega
    · have large : 65536 ≤ m := by omega
      have prev := ih m (by omega) (by omega)
      have hb := budget m large upper lower
      have hpos := slack_positive m (by omega)
      have hp : 0 < m.primeCounting := Nat.pos_of_ne_zero fun h =>
        (by have := Nat.primeCounting_eq_zero_iff.mp h; omega)
      rw [halve]
      change (∑ k ∈ Icc 1 m, ((m / 2 ^ k).primesLE.erase 2).card) +
        (m.primeCounting - 1) + 1 ≤ N.primeCounting + (6 * N / (m.log2 + 2) ^ 2 - 4)
      omega

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1_H1_R1
