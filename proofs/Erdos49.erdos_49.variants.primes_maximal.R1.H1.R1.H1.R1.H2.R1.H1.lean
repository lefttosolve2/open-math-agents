import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Prime.Factorial

/- A lower certificate for the five-layer count. The interval endpoints
are the only data. Boolean tests need only be sound, not complete. -/

namespace OMA.Blocks49
open Finset

def passes (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 65536 ∧ Nat.gcd n (min 255 (n-1)).factorial = 1)

lemma passes_prime {n : ℕ} (h : passes n = true) : n.Prime := by
  obtain ⟨hn, hu, hc⟩ := of_decide_eq_true h
  rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_factorial_iff (by omega : n ≠ 1)] at hc
  by_contra hnp
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hl := (Nat.not_prime_iff_minFac_lt hn).mp hnp
  have : n.minFac ≤ 255 := by nlinarith
  omega

def found (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec false (fun i acc => acc || f i) n

lemma found_spec {f : ℕ → Bool} {n : ℕ} (h : found f n = true) :
    ∃ i ∈ range n, f i = true := by
  induction n with
  | zero => simp [found] at h
  | succ n ih =>
    change (found f n || f n) = true at h
    rcases Bool.or_eq_true_iff.mp h with hl | hr
    · obtain ⟨i, hi, he⟩ := ih hl
      exact ⟨i, range_mono (Nat.le_succ n) hi, he⟩
    · exact ⟨n, mem_range.mpr (by omega), hr⟩

def hit (k p : ℕ) : Bool :=
  decide (2 < p) && passes p &&
    found (fun d => found (fun j => passes (2^(d+1)*p - (2*j+1))) (2^d)) (k-1)

def tally (k n : ℕ) : ℕ :=
  Nat.rec 0 (fun p acc => acc + if hit k p then 1 else 0) n

lemma tally_le (k n : ℕ) :
    tally k n ≤ ((range n).filter fun p =>
      2 < p ∧ p.Prime ∧ ∃ d ∈ range (k-1), ∃ j ∈ range (2^d),
        (2^(d+1)*p - (2*j+1)).Prime).card := by
  have eq : tally k n = ((range n).filter fun p => hit k p = true).card := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      change tally k n + (if hit k n then 1 else 0) = _
      rw [ih, range_add_one]
      by_cases h : hit k n = true <;> simp [filter_insert, h]
  rw [eq]
  apply card_le_card
  intro p hp
  obtain ⟨hr, h⟩ := mem_filter.mp hp
  simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, hw⟩ := found_spec h.2
  obtain ⟨j, hj, hq⟩ := found_spec hw
  exact mem_filter.mpr ⟨hr, h.1.1, passes_prime h.1.2, d, hd, j, hj, passes_prime hq⟩

def total (m n : ℕ) : ℕ :=
  Nat.rec 0 (fun i acc => acc + tally (2+i) (m / 2^i + 1)) n

lemma total_eq (m n : ℕ) : total m n =
    ∑ i ∈ range n, tally (2+i) (m / 2^i + 1) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total m n + tally (2+n) (m / 2^n + 1) = _
    rw [sum_range_succ, ih]

lemma total_le (a m : ℕ) (ham : a ≤ m) :
    total a 5 ≤ ∑ k ∈ Icc 2 6, ((range (m / 2^(k-2) + 1)).filter fun p =>
      2 < p ∧ p.Prime ∧ ∃ d ∈ range (k-1), ∃ j ∈ range (2^d),
        (2^(d+1)*p - (2*j+1)).Prime).card := by
  rw [total_eq, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  apply sum_le_sum
  intro i _
  rw [Nat.add_sub_cancel_left]
  exact (tally_le _ _).trans (card_le_card (filter_subset_filter _
    (range_mono (Nat.add_le_add_right (Nat.div_le_div_right ham) 1))))

def cover : ℕ → List ℕ → Bool
  | a, [] => decide (16384 ≤ a)
  | a, b :: bs =>
    decide (6 * (4*b+3) / (a.log2 + 3)^2 - 4 ≤ total a 5) && cover (b+1) bs

lemma cover_sound (bs : List ℕ) (a m : ℕ) (hc : cover a bs = true)
    (ha : a ≤ m) (hm : m < 16384) :
    ∃ x ≤ m, 6 * (4*m+3) / (m.log2 + 3)^2 - 4 ≤ total x 5 := by
  induction bs generalizing a with
  | nil => simp [cover] at hc; omega
  | cons b bs ih =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases le_or_gt m b with h | h
    · refine ⟨a, ha, le_trans ?_ hc.1⟩
      have hl : a.log2 ≤ m.log2 := by
        simp only [Nat.log2_eq_log_two]
        exact Nat.log_mono_right ha
      apply Nat.sub_le_sub_right
      exact (Nat.div_le_div_right (show 6*(4*m+3) ≤ 6*(4*b+3) by omega)).trans
        (Nat.div_le_div_left (Nat.pow_le_pow_left (Nat.add_le_add_right hl 3) 2) (by positivity))
    · exact ih (b+1) hc.2 h

def ends : List ℕ :=
  [1, 2, 3, 5, 6, 7, 11, 14, 15, 21, 27, 31, 44, 57, 71, 97, 124, 147, 199, 249, 299,
   407, 518, 719, 935, 1121, 1492, 1893, 2252, 2988, 3690, 4360, 5755, 7114, 8389,
   10825, 13353, 15807, 16383]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 50000 in
theorem checked : cover 1 ends = true := by decide +kernel

end OMA.Blocks49

theorem OMA.solution : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m hm hu
  obtain ⟨a, ha, bound⟩ := OMA.Blocks49.cover_sound _ 1 m OMA.Blocks49.checked hm hu
  exact bound.trans (OMA.Blocks49.total_le a m ha)
