import OMAReductions.R_mse_5099977_R1
import Mathlib

/-!
A table of the least witness `k` for each `2 ≤ n ≤ 1000`. Primality of `n + k` and `n k + 1`
is decided by trial division up to the square root, and the whole table is checked by kernel
evaluation.
-/

namespace WitnessTable

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this

/-- Check the witnesses of the list against `n, n + 1, ...`. -/
private def runL (n : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks =>
    (decide (1 ≤ k) && decide (k ≤ n) && sieve (n + k) && sieve (n * k + 1)) && runL (n + 1) ks

private theorem runL_spec (l : List ℕ) : ∀ a : ℕ, runL a l = true → ∀ n : ℕ, a ≤ n →
    n < a + l.length → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
  induction l with
  | nil => intro a _ n lo hi; simp at hi; omega
  | cons k ks ih =>
    intro a h n lo hi
    simp only [runL, Bool.and_eq_true, decide_eq_true_eq, sieve_spec] at h
    by_cases e : n = a
    · subst e
      exact ⟨k, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · refine ih (a + 1) h.2 n (by omega) ?_
      simp only [List.length_cons] at hi
      omega

private def table : List ℕ :=
  [
    1, 2, 1, 2, 1, 4, 5, 2, 1, 2, 1, 4, 3, 2, 1, 6, 1, 10, 3, 2, 1, 6, 13, 4, 3,
    4, 1, 2, 1, 10, 11, 10, 3, 2, 1, 4, 5, 2, 1, 2, 1, 4, 9, 14, 1, 6, 5, 4, 3, 2,
    1, 14, 5, 6, 5, 4, 1, 12, 1, 6, 5, 10, 3, 2, 1, 4, 15, 2, 1, 8, 1, 6, 27, 8, 3,
    6, 1, 4, 3, 2, 1, 6, 5, 12, 11, 20, 1, 12, 7, 6, 5, 4, 3, 2, 1, 4, 5, 2, 1, 6,
    1, 6, 3, 2, 1, 6, 1, 22, 3, 2, 1, 14, 13, 12, 11, 10, 9, 8, 11, 6, 15, 14, 3, 2, 1,
    4, 9, 8, 1, 6, 5, 16, 15, 2, 1, 20, 1, 12, 17, 8, 9, 6, 7, 12, 3, 10, 1, 8, 1, 6,
    5, 4, 3, 2, 1, 10, 9, 20, 13, 6, 1, 4, 17, 2, 1, 14, 25, 4, 9, 26, 1, 6, 19, 4, 5,
    4, 1, 2, 1, 10, 11, 10, 7, 8, 7, 6, 5, 2, 1, 2, 1, 4, 5, 16, 1, 44, 1, 12, 29, 10,
    21, 26, 7, 6, 5, 4, 15, 2, 1, 22, 11, 10, 25, 8, 11, 6, 5, 4, 3, 2, 1, 34, 3, 8, 1,
    24, 1, 12, 3, 2, 1, 6, 5, 4, 3, 14, 1, 2, 1, 10, 9, 20, 7, 6, 5, 30, 21, 2, 1, 18,
    19, 4, 9, 14, 1, 6, 5, 10, 9, 2, 1, 6, 5, 4, 11, 4, 1, 8, 1, 6, 5, 4, 3, 18, 1,
    4, 69, 4, 1, 2, 1, 24, 9, 8, 7, 6, 29, 22, 17, 16, 1, 20, 13, 12, 11, 10, 9, 8, 11, 10,
    5, 4, 7, 6, 1, 4, 29, 2, 1, 6, 1, 54, 65, 2, 1, 30, 19, 18, 17, 32, 15, 14, 7, 6, 23,
    10, 9, 2, 1, 6, 35, 14, 15, 12, 1, 10, 11, 8, 7, 8, 91, 4, 3, 2, 1, 6, 1, 10, 3, 22,
    1, 14, 13, 12, 3, 10, 1, 30, 7, 58, 5, 4, 3, 18, 1, 6, 11, 10, 9, 2, 1, 6, 5, 8, 3,
    20, 1, 18, 39, 8, 1, 36, 13, 12, 15, 14, 1, 42, 7, 6, 9, 64, 25, 6, 1, 34, 35, 22, 1, 8,
    19, 16, 17, 4, 13, 24, 1, 10, 9, 10, 9, 26, 17, 28, 3, 4, 1, 2, 1, 10, 11, 10, 7, 6, 5,
    4, 5, 2, 1, 2, 1, 34, 9, 4, 13, 20, 1, 10, 3, 2, 1, 6, 5, 16, 15, 20, 1, 8, 11, 6,
    11, 14, 13, 2, 1, 30, 21, 2, 1, 6, 1, 24, 15, 56, 1, 20, 19, 10, 9, 8, 19, 36, 5, 4, 3,
    14, 1, 8, 7, 6, 5, 4, 3, 2, 1, 4, 15, 20, 1, 8, 11, 10, 9, 52, 3, 26, 1, 4, 21, 56,
    1, 6, 5, 16, 15, 34, 1, 14, 47, 12, 35, 34, 27, 32, 7, 4, 5, 2, 1, 36, 1, 24, 33, 22, 21,
    36, 29, 28, 17, 26, 9, 30, 7, 12, 11, 26, 19, 38, 1, 22, 5, 14, 19, 2, 1, 10, 9, 14, 7, 6,
    11, 4, 3, 8, 1, 6, 5, 4, 17, 2, 1, 14, 13, 6, 3, 4, 1, 18, 1, 16, 5, 4, 3, 2, 1,
    36, 29, 22, 13, 18, 19, 4, 3, 2, 1, 14, 11, 4, 11, 8, 1, 6, 5, 4, 3, 4, 1, 8, 1, 6,
    5, 14, 9, 26, 1, 6, 5, 4, 3, 2, 1, 60, 29, 2, 1, 60, 1, 22, 27, 10, 21, 30, 29, 18, 15,
    14, 15, 2, 1, 10, 9, 14, 13, 8, 5, 4, 5, 2, 1, 2, 1, 16, 3, 2, 1, 14, 11, 10, 3, 2,
    1, 6, 5, 4, 27, 16, 1, 2, 1, 12, 11, 14, 27, 18, 7, 6, 75, 4, 3, 6, 1, 4, 9, 26, 1,
    14, 5, 22, 11, 28, 1, 74, 7, 6, 33, 4, 21, 12, 1, 10, 9, 34, 25, 56, 13, 4, 41, 2, 1, 18,
    25, 6, 23, 14, 21, 36, 1, 18, 17, 8, 31, 26, 5, 4, 11, 34, 1, 14, 19, 6, 29, 20, 15, 2, 1,
    6, 11, 4, 9, 8, 1, 10, 5, 8, 7, 6, 1, 4, 3, 2, 1, 26, 7, 12, 23, 14, 9, 2, 1, 6,
    5, 16, 7, 2, 1, 16, 71, 10, 1, 8, 25, 24, 5, 4, 21, 6, 1, 42, 3, 2, 1, 24, 35, 36, 11,
    20, 19, 30, 29, 16, 5, 26, 13, 2, 1, 34, 35, 22, 7, 36, 61, 16, 3, 14, 1, 14, 11, 22, 23, 10,
    9, 20, 5, 4, 21, 4, 1, 2, 1, 10, 9, 14, 15, 8, 41, 6, 5, 8, 1, 8, 1, 30, 3, 4, 1,
    26, 1, 10, 29, 28, 31, 6, 23, 18, 27, 20, 1, 38, 17, 12, 21, 10, 13, 8, 7, 16, 5, 8, 3, 6,
    1, 4, 5, 8, 1, 26, 1, 22, 17, 2, 1, 74, 19, 16, 17, 16, 19, 12, 7, 6, 65, 10, 9, 8, 1,
    34, 5, 2, 1, 26, 1, 4, 23, 22, 1, 50, 31, 22, 17, 62, 15, 14, 17, 16, 11, 10, 21, 8, 7, 6,
    45, 4, 3, 2, 1, 30, 21, 10, 1, 26, 29, 6, 15, 52, 3, 20, 1, 22, 17, 8, 15, 14, 5, 4, 21,
    14, 1, 8, 23, 10, 9, 4, 3, 2, 1, 10, 9, 2, 1, 6, 35, 10, 3, 8, 1, 6, 19, 4, 3, 16,
    1, 30, 23, 22, 15, 14, 9, 8, 31, 16, 15, 4, 27, 2, 1, 16, 9, 8, 1, 6, 5, 40, 39, 2, 1,
    14, 19, 4, 11, 10, 1, 14, 29, 12, 5, 10, 9, 2, 1, 18, 69, 16, 25, 14, 1, 24, 11, 34, 9]

set_option maxRecDepth 100000 in
private theorem table_length : table.length = 999 := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_ok : runL 2 table = true := by decide +kernel

end WitnessTable

open WitnessTable in
theorem OMA.solution : OMA.R_mse_5099977_R1.H1 := by
  intro n lo hi
  exact runL_spec table 2 table_ok n lo (by rw [table_length]; omega)
