import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.Prime.Factorial

/- Certify a cover by intervals [a,b]. Use b for the dyadic counts and
the denominator, and a for the prime count and the numerator on the right.
Only the interval endpoints are supplied: Lean computes every prime count. -/

namespace OMA.DyadicTable49

def pc (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i acc => acc + if 2 ≤ i+1 ∧ Nat.gcd (i+1) (min 362 i).factorial = 1
    then 1 else 0) n

lemma test (n : ℕ) (hn : n < 131072) :
    (2 ≤ n ∧ Nat.gcd n (min 362 (n-1)).factorial = 1) ↔ n.Prime := by
  rw [← Nat.coprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨h, hc⟩
    rw [Nat.coprime_factorial_iff (by omega : n ≠ 1)] at hc
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hl := (Nat.not_prime_iff_minFac_lt h).mp hnp
    have hu : n.minFac ≤ 362 := by nlinarith
    omega
  · intro hp
    have := hp.two_le
    exact ⟨hp.two_le, hp.coprime_factorial_of_lt (by omega)⟩

lemma pc_eq (n : ℕ) (hn : n < 131072) : pc n = n.primeCounting := by
  induction n with
  | zero => exact Nat.primeCounting_zero.symm
  | succ n ih =>
    change pc n + (if 2 ≤ n+1 ∧ Nat.gcd (n+1) (min 362 n).factorial = 1
      then 1 else 0) = Nat.count Nat.Prime (n + 1 + 1)
    have ht := test (n+1) hn
    rw [Nat.add_sub_cancel] at ht
    rw [Nat.count_succ, ih (by omega), if_congr ht rfl rfl]
    rfl

def cols (m : ℕ) (k : ℕ) : ℕ :=
  Nat.rec 0 (fun j acc => acc + (pc (m / 2 ^ j) - 1)) k

lemma cols_eq (m k : ℕ) (hm : m < 65536) :
    cols m k = ∑ j ∈ Finset.range k, ((m / 2 ^ j).primeCounting - 1) := by
  induction k with
  | zero => simp [cols]
  | succ k ih =>
    change cols m k + (pc (m / 2 ^ k) - 1) = _
    rw [Finset.sum_range_succ, ih, pc_eq _ ((Nat.div_le_self _ _).trans_lt (by omega))]

def cover : ℕ → List ℕ → Bool
  | a, [] => decide (65536 ≤ a)
  | a, b :: bs =>
    decide (b < 65536 ∧ cols b 16 + 1 ≤ pc (2*a) + (12*a / (b.log2+2)^2 - 4)) &&
      cover (b+1) bs

lemma cover_sound (bs : List ℕ) (a m : ℕ) (hc : cover a bs = true) (ha : a ≤ m)
    (hm : m < 65536) : (∑ j ∈ Finset.range 16, ((m / 2 ^ j).primeCounting - 1)) + 1 ≤
      (2 * m).primeCounting + (12 * m / (m.log2 + 2) ^ 2 - 4) := by
  induction bs generalizing a with
  | nil => simp [cover] at hc; omega
  | cons b bs ih =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hb, htest⟩, hrest⟩ := hc
    by_cases hmb : m ≤ b
    · rw [cols_eq b 16 hb, pc_eq (2*a) (by omega)] at htest
      refine le_trans ?_ (htest.trans ?_)
      · apply Nat.add_le_add_right
        apply Finset.sum_le_sum
        intro j _
        exact Nat.sub_le_sub_right (Nat.monotone_primeCounting (Nat.div_le_div_right hmb)) _
      · apply Nat.add_le_add (Nat.monotone_primeCounting (by omega))
        apply Nat.sub_le_sub_right
        have hl : m.log2 ≤ b.log2 := by
          simp only [Nat.log2_eq_log_two]
          exact Nat.log_mono_right hmb
        exact (Nat.div_le_div_right (show 12*a ≤ 12*m by omega)).trans
          (Nat.div_le_div_left (Nat.pow_le_pow_left (Nat.add_le_add_right hl 2) 2) (by positivity))
    · exact ih (b+1) hrest (by omega)

def ends : List ℕ :=
  [2, 5, 9, 12, 15, 19, 22, 27, 31, 36, 43, 47, 52, 60, 66, 72, 78, 85, 93, 102, 112, 123,
   130, 136, 147, 157, 166, 175, 187, 196, 210, 226, 243, 255, 267, 273, 277, 280, 282, 283,
   291, 301, 313, 327, 346, 366, 385, 408, 430, 456, 481, 508, 513, 522, 537, 555, 576, 598,
   616, 639, 658, 687, 711, 732, 760, 793, 831, 877, 927, 975, 1023, 1038, 1048, 1068, 1092,
   1111, 1125, 1141, 1170, 1200, 1236, 1279, 1306, 1323, 1353, 1407, 1467, 1527, 1587, 1641,
   1698, 1771, 1857, 1953, 2047, 2086, 2128, 2175, 2223, 2268, 2332, 2388, 2436, 2487, 2557,
   2637, 2707, 2788, 2878, 2973, 3087, 3213, 3358, 3511, 3687, 3862, 4071, 4132, 4203, 4272,
   4351, 4446, 4551, 4671, 4797, 4933, 5100, 5278, 5457, 5656, 5850, 6055, 6283, 6546, 6832,
   7126, 7471, 7852, 8191, 8391, 8596, 8820, 9055, 9318, 9597, 9847, 10138, 10458, 10798,
   11181, 11620, 12108, 12646, 13182, 13783, 14437, 15171, 15936, 16383, 16828, 17350, 17902,
   18432, 19047, 19696, 20391, 21117, 21928, 22786, 23725, 24711, 25800, 26973, 28285, 29731,
   31333, 32767, 33748, 34806, 35932, 37122, 38458, 39856, 41386, 43036, 44761, 46662, 48783,
   51060, 53551, 56217, 59067, 62170, 65535]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 150000 in
theorem checked : cover 1 ends = true := by decide +kernel

end OMA.DyadicTable49

theorem OMA.solution : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro m hm hu
  exact OMA.DyadicTable49.cover_sound _ 1 m OMA.DyadicTable49.checked hm hu
