import OMAReductions.R_oeis_a228430_R1_H2_R1
import Mathlib

-- Step oeis-a228430.R1.H2.R1.H1: both Sun representations exist for 321 <= n <= 1500.

/-!
For each n the tables W4 and W3 give a summand x with x ^ 4 + T(n - x), respectively x ^ 3 + T(n - x), prime (T the triangular number).
A trial-division test `isP` with constant fuel is proved sound for primality; the table is checked by
`decide +kernel` in blocks of twenty values of n (each block kept as a `PLift` definition).
-/

namespace OMA.P_oeis_a228430_R1_H2_R1_H1

/-- Trial division with fuel: `nd n f d` checks that no `m` with `d ≤ m` and `m * m ≤ n` divides `n`. -/
def nd (n : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (n < d * d)
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else nd n f (d + 1)

theorem nd_sound (n : ℕ) : ∀ f d, nd n f d = true →
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d h m hdm hmn
    simp only [nd, decide_eq_true_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | succ f ih =>
    intro d h m hdm hmn hdiv
    simp only [nd] at h
    by_cases h1 : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h
        exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmn hdiv

/-- Boolean primality test. -/
def isP (n : ℕ) : Bool := decide (2 ≤ n) && nd n 6000 2

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun m hm hms => nd_sound n 6000 2 h.2 m hm (Nat.le_sqrt.mp hms)⟩

/-- The test at `n`: the table entry `x` for `n` is positive, below `n`, and
`x ^ e + T(n - x)` passes the primality test. -/
def ok (e : ℕ) (W : List ℕ) (n : ℕ) : Bool :=
  decide (0 < W.getD (n - 321) 0) && decide (W.getD (n - 321) 0 < n) &&
    isP (W.getD (n - 321) 0 ^ e + (n - W.getD (n - 321) 0) * (n - W.getD (n - 321) 0 + 1) / 2)

/-- The test on the whole block `lo ≤ n ≤ hi`. -/
def chk (e : ℕ) (W : List ℕ) (lo hi : ℕ) : Bool := (List.range' lo (hi + 1 - lo)).all (ok e W)

theorem chk_sound (e : ℕ) (W : List ℕ) (lo hi : ℕ) (h : chk e W lo hi = true) (n : ℕ)
    (h1 : lo ≤ n) (h2 : n ≤ hi) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ e + y * (y + 1) / 2).Prime := by
  have hm : n ∈ List.range' lo (hi + 1 - lo) := by
    rw [List.mem_range'_1]
    omega
  have h3 := List.all_eq_true.mp h n hm
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨hx0, hxn⟩, hp⟩ := h3
  exact ⟨W.getD (n - 321) 0, n - W.getD (n - 321) 0, hx0, by omega, by omega, isP_sound _ hp⟩

/-- The summand `x` of the quartic representation, for `n = 321, 322, ..., 1500`. -/
def W4 : List ℕ :=
  [1, 8, 10, 22, 8, 4, 14, 1, 4, 7, 3, 2, 4, 8, 22, 25, 5, 7, 7, 6, 5, 8, 18, 1, 1, 3, 11, 5, 1,
   11, 2, 2, 1, 4, 2, 2, 5, 8, 11, 1, 5, 8, 2, 1, 1, 7, 19, 25, 13, 19, 2, 10, 1, 4, 2, 1, 1, 4,
   3, 2, 8, 3, 7, 17, 16, 7, 11, 1, 4, 7, 15, 2, 1, 3, 7, 5, 1, 8, 11, 1, 4, 4, 10, 2, 41, 8, 2,
   5, 1, 11, 7, 5, 5, 7, 3, 14, 5, 4, 23, 1, 1, 7, 7, 2, 4, 16, 6, 10, 1, 3, 2, 1, 1, 4, 7, 14,
   1, 4, 6, 1, 1, 3, 14, 1, 16, 7, 2, 1, 37, 7, 18, 10, 4, 31, 46, 5, 4, 7, 7, 18, 1, 4, 10, 14,
   1, 4, 22, 1, 8, 8, 7, 5, 13, 16, 54, 1, 5, 3, 22, 14, 4, 16, 19, 6, 1, 7, 7, 5, 8, 27, 7, 14,
   8, 4, 2, 1, 4, 28, 18, 17, 17, 11, 10, 1, 1, 8, 2, 2, 1, 8, 6, 1, 4, 8, 7, 2, 1, 4, 2, 2, 1,
   4, 7, 2, 4, 7, 26, 2, 13, 16, 34, 2, 5, 7, 2, 5, 4, 3, 19, 1, 4, 8, 7, 18, 8, 4, 7, 10, 1, 7,
   2, 1, 1, 8, 11, 1, 4, 4, 3, 1, 1, 3, 7, 34, 4, 19, 2, 6, 16, 7, 7, 1, 5, 12, 7, 1, 4, 7, 11,
   1, 1, 20, 18, 14, 4, 4, 10, 22, 21, 16, 19, 9, 20, 8, 18, 17, 1, 7, 7, 13, 5, 4, 7, 1, 1, 4,
   7, 22, 1, 3, 10, 5, 9, 8, 34, 1, 13, 4, 2, 14, 4, 19, 2, 1, 4, 28, 7, 1, 1, 44, 22, 25, 1, 4,
   14, 10, 1, 7, 22, 1, 4, 7, 3, 2, 28, 3, 7, 2, 1, 8, 11, 1, 5, 7, 7, 5, 1, 12, 7, 46, 1, 7, 11,
   6, 16, 7, 2, 1, 44, 4, 2, 1, 1, 23, 2, 14, 5, 8, 2, 1, 4, 3, 11, 2, 1, 4, 7, 1, 4, 11, 15, 1,
   1, 3, 7, 1, 4, 4, 26, 13, 8, 7, 7, 2, 1, 16, 34, 1, 8, 4, 11, 6, 5, 64, 2, 1, 1, 4, 14, 22, 5,
   28, 23, 14, 13, 7, 2, 5, 17, 7, 11, 10, 8, 43, 19, 2, 1, 4, 2, 14, 1, 55, 7, 2, 4, 11, 19, 5,
   8, 16, 3, 1, 4, 11, 19, 2, 9, 7, 14, 13, 1, 8, 2, 14, 1, 3, 11, 1, 12, 8, 10, 1, 13, 7, 11, 2,
   13, 7, 7, 17, 12, 4, 19, 2, 8, 16, 2, 10, 1, 12, 23, 10, 8, 4, 7, 2, 8, 20, 7, 1, 1, 3, 7, 1,
   9, 7, 2, 14, 17, 4, 2, 1, 8, 3, 2, 5, 1, 19, 11, 2, 8, 31, 6, 2, 16, 8, 10, 1, 16, 7, 43, 6,
   1, 8, 7, 5, 25, 4, 2, 1, 8, 4, 7, 6, 1, 16, 15, 1, 8, 3, 19, 5, 1, 8, 7, 1, 8, 16, 6, 34, 4,
   8, 7, 1, 9, 8, 10, 9, 1, 4, 6, 2, 1, 3, 19, 2, 4, 4, 7, 2, 1, 8, 3, 29, 4, 3, 26, 2, 1, 19, 2,
   5, 13, 8, 26, 5, 5, 4, 2, 26, 8, 8, 19, 9, 49, 4, 11, 1, 29, 4, 14, 2, 8, 7, 7, 6, 8, 8, 2,
   13, 4, 4, 2, 1, 1, 31, 7, 2, 4, 8, 2, 1, 4, 19, 47, 5, 1, 8, 19, 14, 1, 7, 2, 1, 1, 7, 2, 1,
   12, 4, 26, 6, 5, 7, 3, 5, 5, 3, 11, 2, 9, 7, 7, 2, 8, 4, 3, 1, 37, 3, 7, 1, 25, 7, 2, 17, 5,
   4, 2, 2, 8, 23, 19, 17, 1, 8, 11, 42, 1, 7, 2, 1, 5, 12, 7, 1, 4, 7, 11, 54, 1, 8, 7, 17, 16,
   8, 10, 2, 12, 7, 7, 9, 1, 8, 11, 1, 5, 3, 11, 1, 5, 23, 7, 1, 1, 11, 19, 17, 68, 36, 10, 1, 5,
   7, 2, 5, 16, 4, 22, 38, 8, 15, 19, 37, 8, 4, 38, 1, 13, 8, 6, 37, 8, 4, 19, 1, 5, 8, 7, 2, 5,
   8, 50, 1, 8, 3, 2, 13, 8, 8, 22, 5, 1, 7, 2, 22, 1, 4, 7, 2, 4, 16, 14, 2, 4, 7, 3, 10, 17, 7,
   10, 1, 1, 16, 11, 2, 4, 8, 2, 17, 1, 4, 7, 1, 29, 11, 2, 1, 1, 7, 14, 1, 4, 7, 7, 14, 4, 7, 2,
   6, 8, 4, 3, 14, 1, 8, 19, 5, 8, 4, 7, 14, 1, 23, 2, 5, 8, 7, 11, 2, 4, 7, 7, 1, 4, 4, 3, 1,
   28, 8, 11, 13, 8, 8, 19, 5, 1, 8, 7, 49, 1, 19, 23, 14, 13, 4, 7, 2, 1, 19, 3, 2, 4, 19, 22,
   13, 5, 4, 7, 13, 8, 19, 6, 2, 16, 8, 2, 1, 1, 8, 23, 9, 4, 31, 2, 10, 4, 3, 14, 13, 4, 4, 22,
   18, 16, 4, 10, 34, 1, 12, 19, 1, 12, 4, 26, 1, 16, 11, 7, 1, 1, 3, 2, 41, 1, 16, 11, 9, 4, 11,
   34, 5, 13, 8, 11, 26, 5, 8, 11, 2, 1, 8, 6, 1, 8, 4, 22, 29, 1, 4, 11, 9, 1, 16, 11, 2, 5, 7,
   22, 2, 5, 11, 7, 2, 1, 19, 19, 2, 4, 3, 14, 14, 1, 8, 7, 2, 4, 4, 2, 1, 5, 7, 7, 13, 4, 8, 2,
   1, 1, 7, 14, 5, 4, 27, 11, 1, 1, 7, 7, 1, 5, 4, 7, 2, 8, 7, 7, 5, 9, 7, 2, 9, 5, 4, 6, 5, 8,
   4, 7, 13, 5, 8, 11, 6, 4, 8, 6, 2, 16, 4, 31, 14, 8, 4, 7, 22, 1, 8, 18, 26, 4, 4, 23, 2, 1,
   7, 11, 6, 13, 8, 6, 5, 1, 7, 11, 25, 5, 4, 14, 22, 16, 4, 6, 37, 1, 3, 35, 2, 16, 7, 26, 5, 1,
   4, 6, 5, 1, 3, 19, 22, 9, 7, 2, 1, 76, 16, 3, 10, 8, 4, 19, 1, 4, 23, 19, 5, 4, 7, 3, 26, 5,
   4, 2, 2, 8, 20, 26, 1, 4, 4, 6, 1, 5, 8, 2, 1, 9, 16, 2, 2, 1, 7, 3, 14, 13, 4, 22, 1, 9, 16,
   11, 5, 1, 19, 18, 13, 4, 3, 14, 14, 5, 40, 7, 2, 1, 4, 2, 13, 1, 7, 7, 2, 4, 4, 2, 6, 5, 4, 2,
   2, 1, 8, 23, 29, 1, 7, 11, 5, 1, 11, 6, 10, 13, 4, 7, 2, 1, 16, 7, 1, 17, 4, 26, 1, 1, 3, 2,
   13, 4, 8, 23, 5, 4, 7, 3, 1, 8, 4, 34, 1]

/-- The summand `x` of the cubic representation, for `n = 321, 322, ..., 1500`. -/
def W3 : List ℕ :=
  [1, 31, 11, 22, 16, 4, 67, 1, 29, 16, 2, 2, 16, 3, 2, 22, 20, 4, 7, 81, 8, 16, 10, 1, 1, 3, 2,
   13, 1, 16, 19, 26, 1, 28, 6, 10, 37, 7, 11, 1, 5, 7, 46, 1, 1, 16, 3, 2, 28, 11, 23, 22, 1, 4,
   7, 1, 1, 19, 2, 17, 4, 7, 11, 37, 12, 7, 7, 1, 16, 112, 6, 2, 1, 19, 31, 25, 1, 8, 22, 1, 8,
   7, 19, 14, 37, 16, 2, 13, 1, 7, 7, 2, 5, 4, 6, 10, 16, 7, 38, 1, 1, 20, 10, 2, 41, 4, 2, 34,
   1, 7, 2, 1, 1, 8, 46, 9, 1, 19, 7, 1, 1, 8, 10, 1, 16, 4, 10, 1, 8, 7, 7, 2, 4, 8, 31, 70, 5,
   4, 79, 42, 1, 31, 6, 2, 1, 7, 7, 1, 9, 112, 7, 21, 25, 4, 6, 1, 16, 11, 22, 142, 4, 32, 31, 2,
   1, 7, 7, 14, 73, 52, 2, 22, 4, 23, 7, 1, 5, 28, 7, 41, 4, 3, 11, 1, 1, 4, 10, 18, 1, 31, 2, 1,
   13, 3, 2, 34, 1, 8, 7, 41, 1, 7, 15, 2, 52, 7, 83, 25, 4, 7, 22, 33, 4, 4, 2, 5, 13, 15, 2, 1,
   13, 8, 7, 6, 17, 19, 2, 10, 1, 12, 11, 1, 1, 7, 7, 1, 5, 7, 3, 1, 1, 8, 2, 58, 32, 11, 31, 6,
   16, 16, 7, 1, 4, 12, 47, 1, 8, 4, 43, 1, 1, 28, 2, 2, 172, 3, 38, 10, 4, 7, 7, 18, 4, 16, 2,
   5, 1, 3, 14, 22, 4, 16, 7, 1, 1, 7, 15, 17, 1, 11, 2, 10, 9, 4, 106, 1, 16, 4, 3, 37, 4, 16,
   2, 1, 32, 7, 7, 1, 1, 52, 7, 5, 1, 4, 11, 22, 1, 4, 7, 1, 16, 31, 6, 2, 16, 3, 7, 37, 1, 16,
   19, 1, 5, 4, 2, 14, 1, 3, 19, 37, 1, 7, 10, 6, 61, 4, 2, 1, 4, 31, 58, 1, 1, 11, 67, 5, 13,
   16, 3, 1, 28, 20, 11, 13, 1, 8, 46, 1, 17, 16, 3, 1, 1, 8, 2, 1, 32, 4, 22, 17, 5, 16, 6, 49,
   1, 4, 10, 1, 13, 7, 19, 5, 8, 19, 27, 1, 1, 11, 14, 46, 8, 7, 19, 2, 37, 7, 2, 2, 4, 7, 2,
   217, 13, 16, 82, 5, 1, 28, 11, 41, 1, 3, 34, 22, 17, 7, 31, 2, 8, 7, 2, 1, 4, 8, 22, 37, 12,
   28, 67, 2, 1, 43, 10, 2, 1, 4, 35, 1, 16, 16, 7, 1, 4, 19, 22, 2, 40, 16, 2, 106, 4, 11, 10,
   9, 32, 7, 7, 25, 1, 16, 19, 46, 16, 4, 247, 10, 17, 31, 6, 1, 1, 7, 14, 1, 16, 4, 43, 2, 16,
   7, 3, 1, 40, 3, 2, 37, 1, 4, 22, 6, 16, 16, 7, 34, 52, 3, 11, 1, 4, 11, 10, 2, 1, 16, 6, 13,
   40, 4, 2, 1, 4, 7, 31, 2, 1, 43, 15, 1, 16, 11, 7, 22, 1, 8, 91, 1, 8, 16, 6, 97, 16, 12, 2,
   1, 16, 8, 10, 5, 1, 16, 2, 2, 1, 4, 2, 25, 5, 8, 7, 26, 1, 43, 2, 14, 37, 11, 22, 34, 1, 16,
   67, 6, 16, 19, 22, 50, 97, 7, 2, 37, 4, 16, 19, 6, 32, 4, 35, 1, 4, 16, 14, 61, 8, 16, 46, 6,
   8, 4, 6, 17, 4, 8, 23, 1, 1, 7, 7, 5, 4, 67, 2, 1, 13, 4, 7, 49, 1, 16, 34, 2, 1, 7, 15, 1, 1,
   8, 26, 1, 28, 31, 22, 5, 4, 16, 6, 53, 25, 3, 19, 22, 5, 8, 7, 21, 101, 19, 15, 1, 28, 16, 14,
   1, 5, 4, 31, 14, 25, 7, 3, 2, 13, 7, 14, 58, 1, 4, 22, 5, 1, 31, 11, 1, 16, 16, 7, 1, 13, 11,
   7, 6, 1, 40, 3, 13, 292, 11, 2, 22, 8, 11, 7, 30, 1, 4, 51, 1, 28, 4, 7, 1, 4, 16, 7, 1, 1,
   16, 3, 2, 52, 7, 7, 1, 4, 19, 31, 2, 8, 4, 7, 86, 4, 3, 10, 82, 81, 16, 67, 1, 4, 31, 2, 5, 4,
   12, 71, 1, 5, 16, 22, 37, 4, 31, 3, 1, 16, 16, 2, 37, 13, 16, 10, 2, 1, 16, 46, 5, 1, 8, 11,
   22, 9, 7, 31, 2, 52, 16, 2, 49, 4, 11, 2, 1, 1, 8, 7, 2, 13, 43, 19, 37, 1, 3, 2, 1, 36, 16,
   7, 1, 1, 7, 3, 1, 64, 4, 7, 22, 21, 11, 58, 2, 4, 7, 3, 37, 1, 3, 2, 34, 13, 7, 67, 6, 1, 16,
   2, 2, 16, 35, 22, 157, 5, 7, 7, 1, 16, 7, 3, 1, 28, 16, 2, 37, 8, 4, 106, 21, 1, 7, 7, 26, 1,
   16, 7, 22, 16, 16, 10, 9, 1, 76, 2, 10, 25, 4, 11, 10, 16, 4, 7, 21, 4, 76, 2, 13, 16, 3, 7,
   1, 1, 31, 7, 21, 8, 7, 6, 17, 16, 8, 2, 22, 9, 8, 34, 9, 32, 4, 2, 5, 1, 16, 19, 1, 4, 7, 151,
   1, 8, 31, 7, 1, 1, 23, 7, 13, 1, 7, 10, 18, 16, 7, 6, 26, 4, 3, 2, 37, 5, 8, 19, 6, 1, 7, 2,
   1, 37, 15, 50, 58, 1, 16, 7, 2, 1, 16, 6, 13, 16, 3, 11, 22, 9, 11, 7, 9, 1, 52, 3, 2, 28, 36,
   11, 97, 1, 8, 7, 2, 13, 7, 11, 1, 52, 16, 14, 13, 32, 8, 31, 1, 1, 7, 3, 2, 13, 3, 86, 1, 1,
   4, 19, 1, 17, 100, 11, 13, 37, 11, 31, 130, 73, 32, 7, 2, 4, 4, 2, 26, 13, 12, 23, 166, 8, 11,
   10, 6, 16, 4, 7, 13, 4, 16, 34, 10, 8, 7, 67, 6, 1, 19, 6, 2, 16, 3, 10, 58, 1, 7, 7, 2, 4,
   16, 2, 5, 1, 7, 11, 13, 8, 16, 7, 21, 4, 7, 27, 29, 1, 4, 2, 22, 44, 31, 10, 17, 1, 43, 7, 26,
   1, 4, 22, 37, 5, 20, 7, 1, 16, 16, 11, 5, 4, 12, 10, 1, 9, 7, 7, 6, 16, 7, 3, 37, 16, 3, 10,
   49, 12, 8, 31, 1, 8, 16, 30, 1, 16, 43, 22, 1, 16, 16, 19, 6, 1, 16, 3, 41, 301, 3, 2, 1, 4,
   16, 10, 2, 1, 4, 47, 2, 25, 3, 7, 82, 9, 8, 22, 2, 1, 16, 15, 2, 1, 11, 19, 25, 5, 4, 31, 5,
   13, 7, 3, 2, 1, 15, 2, 22, 1, 4, 58, 14, 1, 16, 6, 5, 4, 12, 7, 13, 1, 7, 7, 1, 5, 40, 11, 1,
   1, 4, 22, 37, 8, 11, 43, 2, 17, 4, 82, 1, 16, 12, 2, 1]

def c4_0 : PLift (chk 4 W4 321 340 = true) := ⟨by decide +kernel⟩
def c4_1 : PLift (chk 4 W4 341 360 = true) := ⟨by decide +kernel⟩
def c4_2 : PLift (chk 4 W4 361 380 = true) := ⟨by decide +kernel⟩
def c4_3 : PLift (chk 4 W4 381 400 = true) := ⟨by decide +kernel⟩
def c4_4 : PLift (chk 4 W4 401 420 = true) := ⟨by decide +kernel⟩
def c4_5 : PLift (chk 4 W4 421 440 = true) := ⟨by decide +kernel⟩
def c4_6 : PLift (chk 4 W4 441 460 = true) := ⟨by decide +kernel⟩
def c4_7 : PLift (chk 4 W4 461 480 = true) := ⟨by decide +kernel⟩
def c4_8 : PLift (chk 4 W4 481 500 = true) := ⟨by decide +kernel⟩
def c4_9 : PLift (chk 4 W4 501 520 = true) := ⟨by decide +kernel⟩
def c4_10 : PLift (chk 4 W4 521 540 = true) := ⟨by decide +kernel⟩
def c4_11 : PLift (chk 4 W4 541 560 = true) := ⟨by decide +kernel⟩
def c4_12 : PLift (chk 4 W4 561 580 = true) := ⟨by decide +kernel⟩
def c4_13 : PLift (chk 4 W4 581 600 = true) := ⟨by decide +kernel⟩
def c4_14 : PLift (chk 4 W4 601 620 = true) := ⟨by decide +kernel⟩
def c4_15 : PLift (chk 4 W4 621 640 = true) := ⟨by decide +kernel⟩
def c4_16 : PLift (chk 4 W4 641 660 = true) := ⟨by decide +kernel⟩
def c4_17 : PLift (chk 4 W4 661 680 = true) := ⟨by decide +kernel⟩
def c4_18 : PLift (chk 4 W4 681 700 = true) := ⟨by decide +kernel⟩
def c4_19 : PLift (chk 4 W4 701 720 = true) := ⟨by decide +kernel⟩
def c4_20 : PLift (chk 4 W4 721 740 = true) := ⟨by decide +kernel⟩
def c4_21 : PLift (chk 4 W4 741 760 = true) := ⟨by decide +kernel⟩
def c4_22 : PLift (chk 4 W4 761 780 = true) := ⟨by decide +kernel⟩
def c4_23 : PLift (chk 4 W4 781 800 = true) := ⟨by decide +kernel⟩
def c4_24 : PLift (chk 4 W4 801 820 = true) := ⟨by decide +kernel⟩
def c4_25 : PLift (chk 4 W4 821 840 = true) := ⟨by decide +kernel⟩
def c4_26 : PLift (chk 4 W4 841 860 = true) := ⟨by decide +kernel⟩
def c4_27 : PLift (chk 4 W4 861 880 = true) := ⟨by decide +kernel⟩
def c4_28 : PLift (chk 4 W4 881 900 = true) := ⟨by decide +kernel⟩
def c4_29 : PLift (chk 4 W4 901 920 = true) := ⟨by decide +kernel⟩
def c4_30 : PLift (chk 4 W4 921 940 = true) := ⟨by decide +kernel⟩
def c4_31 : PLift (chk 4 W4 941 960 = true) := ⟨by decide +kernel⟩
def c4_32 : PLift (chk 4 W4 961 980 = true) := ⟨by decide +kernel⟩
def c4_33 : PLift (chk 4 W4 981 1000 = true) := ⟨by decide +kernel⟩
def c4_34 : PLift (chk 4 W4 1001 1020 = true) := ⟨by decide +kernel⟩
def c4_35 : PLift (chk 4 W4 1021 1040 = true) := ⟨by decide +kernel⟩
def c4_36 : PLift (chk 4 W4 1041 1060 = true) := ⟨by decide +kernel⟩
def c4_37 : PLift (chk 4 W4 1061 1080 = true) := ⟨by decide +kernel⟩
def c4_38 : PLift (chk 4 W4 1081 1100 = true) := ⟨by decide +kernel⟩
def c4_39 : PLift (chk 4 W4 1101 1120 = true) := ⟨by decide +kernel⟩
def c4_40 : PLift (chk 4 W4 1121 1140 = true) := ⟨by decide +kernel⟩
def c4_41 : PLift (chk 4 W4 1141 1160 = true) := ⟨by decide +kernel⟩
def c4_42 : PLift (chk 4 W4 1161 1180 = true) := ⟨by decide +kernel⟩
def c4_43 : PLift (chk 4 W4 1181 1200 = true) := ⟨by decide +kernel⟩
def c4_44 : PLift (chk 4 W4 1201 1220 = true) := ⟨by decide +kernel⟩
def c4_45 : PLift (chk 4 W4 1221 1240 = true) := ⟨by decide +kernel⟩
def c4_46 : PLift (chk 4 W4 1241 1260 = true) := ⟨by decide +kernel⟩
def c4_47 : PLift (chk 4 W4 1261 1280 = true) := ⟨by decide +kernel⟩
def c4_48 : PLift (chk 4 W4 1281 1300 = true) := ⟨by decide +kernel⟩
def c4_49 : PLift (chk 4 W4 1301 1320 = true) := ⟨by decide +kernel⟩
def c4_50 : PLift (chk 4 W4 1321 1340 = true) := ⟨by decide +kernel⟩
def c4_51 : PLift (chk 4 W4 1341 1360 = true) := ⟨by decide +kernel⟩
def c4_52 : PLift (chk 4 W4 1361 1380 = true) := ⟨by decide +kernel⟩
def c4_53 : PLift (chk 4 W4 1381 1400 = true) := ⟨by decide +kernel⟩
def c4_54 : PLift (chk 4 W4 1401 1420 = true) := ⟨by decide +kernel⟩
def c4_55 : PLift (chk 4 W4 1421 1440 = true) := ⟨by decide +kernel⟩
def c4_56 : PLift (chk 4 W4 1441 1460 = true) := ⟨by decide +kernel⟩
def c4_57 : PLift (chk 4 W4 1461 1480 = true) := ⟨by decide +kernel⟩
def c4_58 : PLift (chk 4 W4 1481 1500 = true) := ⟨by decide +kernel⟩
def c3_0 : PLift (chk 3 W3 321 340 = true) := ⟨by decide +kernel⟩
def c3_1 : PLift (chk 3 W3 341 360 = true) := ⟨by decide +kernel⟩
def c3_2 : PLift (chk 3 W3 361 380 = true) := ⟨by decide +kernel⟩
def c3_3 : PLift (chk 3 W3 381 400 = true) := ⟨by decide +kernel⟩
def c3_4 : PLift (chk 3 W3 401 420 = true) := ⟨by decide +kernel⟩
def c3_5 : PLift (chk 3 W3 421 440 = true) := ⟨by decide +kernel⟩
def c3_6 : PLift (chk 3 W3 441 460 = true) := ⟨by decide +kernel⟩
def c3_7 : PLift (chk 3 W3 461 480 = true) := ⟨by decide +kernel⟩
def c3_8 : PLift (chk 3 W3 481 500 = true) := ⟨by decide +kernel⟩
def c3_9 : PLift (chk 3 W3 501 520 = true) := ⟨by decide +kernel⟩
def c3_10 : PLift (chk 3 W3 521 540 = true) := ⟨by decide +kernel⟩
def c3_11 : PLift (chk 3 W3 541 560 = true) := ⟨by decide +kernel⟩
def c3_12 : PLift (chk 3 W3 561 580 = true) := ⟨by decide +kernel⟩
def c3_13 : PLift (chk 3 W3 581 600 = true) := ⟨by decide +kernel⟩
def c3_14 : PLift (chk 3 W3 601 620 = true) := ⟨by decide +kernel⟩
def c3_15 : PLift (chk 3 W3 621 640 = true) := ⟨by decide +kernel⟩
def c3_16 : PLift (chk 3 W3 641 660 = true) := ⟨by decide +kernel⟩
def c3_17 : PLift (chk 3 W3 661 680 = true) := ⟨by decide +kernel⟩
def c3_18 : PLift (chk 3 W3 681 700 = true) := ⟨by decide +kernel⟩
def c3_19 : PLift (chk 3 W3 701 720 = true) := ⟨by decide +kernel⟩
def c3_20 : PLift (chk 3 W3 721 740 = true) := ⟨by decide +kernel⟩
def c3_21 : PLift (chk 3 W3 741 760 = true) := ⟨by decide +kernel⟩
def c3_22 : PLift (chk 3 W3 761 780 = true) := ⟨by decide +kernel⟩
def c3_23 : PLift (chk 3 W3 781 800 = true) := ⟨by decide +kernel⟩
def c3_24 : PLift (chk 3 W3 801 820 = true) := ⟨by decide +kernel⟩
def c3_25 : PLift (chk 3 W3 821 840 = true) := ⟨by decide +kernel⟩
def c3_26 : PLift (chk 3 W3 841 860 = true) := ⟨by decide +kernel⟩
def c3_27 : PLift (chk 3 W3 861 880 = true) := ⟨by decide +kernel⟩
def c3_28 : PLift (chk 3 W3 881 900 = true) := ⟨by decide +kernel⟩
def c3_29 : PLift (chk 3 W3 901 920 = true) := ⟨by decide +kernel⟩
def c3_30 : PLift (chk 3 W3 921 940 = true) := ⟨by decide +kernel⟩
def c3_31 : PLift (chk 3 W3 941 960 = true) := ⟨by decide +kernel⟩
def c3_32 : PLift (chk 3 W3 961 980 = true) := ⟨by decide +kernel⟩
def c3_33 : PLift (chk 3 W3 981 1000 = true) := ⟨by decide +kernel⟩
def c3_34 : PLift (chk 3 W3 1001 1020 = true) := ⟨by decide +kernel⟩
def c3_35 : PLift (chk 3 W3 1021 1040 = true) := ⟨by decide +kernel⟩
def c3_36 : PLift (chk 3 W3 1041 1060 = true) := ⟨by decide +kernel⟩
def c3_37 : PLift (chk 3 W3 1061 1080 = true) := ⟨by decide +kernel⟩
def c3_38 : PLift (chk 3 W3 1081 1100 = true) := ⟨by decide +kernel⟩
def c3_39 : PLift (chk 3 W3 1101 1120 = true) := ⟨by decide +kernel⟩
def c3_40 : PLift (chk 3 W3 1121 1140 = true) := ⟨by decide +kernel⟩
def c3_41 : PLift (chk 3 W3 1141 1160 = true) := ⟨by decide +kernel⟩
def c3_42 : PLift (chk 3 W3 1161 1180 = true) := ⟨by decide +kernel⟩
def c3_43 : PLift (chk 3 W3 1181 1200 = true) := ⟨by decide +kernel⟩
def c3_44 : PLift (chk 3 W3 1201 1220 = true) := ⟨by decide +kernel⟩
def c3_45 : PLift (chk 3 W3 1221 1240 = true) := ⟨by decide +kernel⟩
def c3_46 : PLift (chk 3 W3 1241 1260 = true) := ⟨by decide +kernel⟩
def c3_47 : PLift (chk 3 W3 1261 1280 = true) := ⟨by decide +kernel⟩
def c3_48 : PLift (chk 3 W3 1281 1300 = true) := ⟨by decide +kernel⟩
def c3_49 : PLift (chk 3 W3 1301 1320 = true) := ⟨by decide +kernel⟩
def c3_50 : PLift (chk 3 W3 1321 1340 = true) := ⟨by decide +kernel⟩
def c3_51 : PLift (chk 3 W3 1341 1360 = true) := ⟨by decide +kernel⟩
def c3_52 : PLift (chk 3 W3 1361 1380 = true) := ⟨by decide +kernel⟩
def c3_53 : PLift (chk 3 W3 1381 1400 = true) := ⟨by decide +kernel⟩
def c3_54 : PLift (chk 3 W3 1401 1420 = true) := ⟨by decide +kernel⟩
def c3_55 : PLift (chk 3 W3 1421 1440 = true) := ⟨by decide +kernel⟩
def c3_56 : PLift (chk 3 W3 1441 1460 = true) := ⟨by decide +kernel⟩
def c3_57 : PLift (chk 3 W3 1461 1480 = true) := ⟨by decide +kernel⟩
def c3_58 : PLift (chk 3 W3 1481 1500 = true) := ⟨by decide +kernel⟩

end OMA.P_oeis_a228430_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a228430_R1_H2_R1.H1 := by
  open OMA.P_oeis_a228430_R1_H2_R1_H1 in
  refine ⟨?_, ?_⟩
  · intro n hlo hhi
    by_cases h0 : n ≤ 340
    · exact chk_sound 4 W4 321 340 c4_0.down n (by omega) h0
    by_cases h1 : n ≤ 360
    · exact chk_sound 4 W4 341 360 c4_1.down n (by omega) h1
    by_cases h2 : n ≤ 380
    · exact chk_sound 4 W4 361 380 c4_2.down n (by omega) h2
    by_cases h3 : n ≤ 400
    · exact chk_sound 4 W4 381 400 c4_3.down n (by omega) h3
    by_cases h4 : n ≤ 420
    · exact chk_sound 4 W4 401 420 c4_4.down n (by omega) h4
    by_cases h5 : n ≤ 440
    · exact chk_sound 4 W4 421 440 c4_5.down n (by omega) h5
    by_cases h6 : n ≤ 460
    · exact chk_sound 4 W4 441 460 c4_6.down n (by omega) h6
    by_cases h7 : n ≤ 480
    · exact chk_sound 4 W4 461 480 c4_7.down n (by omega) h7
    by_cases h8 : n ≤ 500
    · exact chk_sound 4 W4 481 500 c4_8.down n (by omega) h8
    by_cases h9 : n ≤ 520
    · exact chk_sound 4 W4 501 520 c4_9.down n (by omega) h9
    by_cases h10 : n ≤ 540
    · exact chk_sound 4 W4 521 540 c4_10.down n (by omega) h10
    by_cases h11 : n ≤ 560
    · exact chk_sound 4 W4 541 560 c4_11.down n (by omega) h11
    by_cases h12 : n ≤ 580
    · exact chk_sound 4 W4 561 580 c4_12.down n (by omega) h12
    by_cases h13 : n ≤ 600
    · exact chk_sound 4 W4 581 600 c4_13.down n (by omega) h13
    by_cases h14 : n ≤ 620
    · exact chk_sound 4 W4 601 620 c4_14.down n (by omega) h14
    by_cases h15 : n ≤ 640
    · exact chk_sound 4 W4 621 640 c4_15.down n (by omega) h15
    by_cases h16 : n ≤ 660
    · exact chk_sound 4 W4 641 660 c4_16.down n (by omega) h16
    by_cases h17 : n ≤ 680
    · exact chk_sound 4 W4 661 680 c4_17.down n (by omega) h17
    by_cases h18 : n ≤ 700
    · exact chk_sound 4 W4 681 700 c4_18.down n (by omega) h18
    by_cases h19 : n ≤ 720
    · exact chk_sound 4 W4 701 720 c4_19.down n (by omega) h19
    by_cases h20 : n ≤ 740
    · exact chk_sound 4 W4 721 740 c4_20.down n (by omega) h20
    by_cases h21 : n ≤ 760
    · exact chk_sound 4 W4 741 760 c4_21.down n (by omega) h21
    by_cases h22 : n ≤ 780
    · exact chk_sound 4 W4 761 780 c4_22.down n (by omega) h22
    by_cases h23 : n ≤ 800
    · exact chk_sound 4 W4 781 800 c4_23.down n (by omega) h23
    by_cases h24 : n ≤ 820
    · exact chk_sound 4 W4 801 820 c4_24.down n (by omega) h24
    by_cases h25 : n ≤ 840
    · exact chk_sound 4 W4 821 840 c4_25.down n (by omega) h25
    by_cases h26 : n ≤ 860
    · exact chk_sound 4 W4 841 860 c4_26.down n (by omega) h26
    by_cases h27 : n ≤ 880
    · exact chk_sound 4 W4 861 880 c4_27.down n (by omega) h27
    by_cases h28 : n ≤ 900
    · exact chk_sound 4 W4 881 900 c4_28.down n (by omega) h28
    by_cases h29 : n ≤ 920
    · exact chk_sound 4 W4 901 920 c4_29.down n (by omega) h29
    by_cases h30 : n ≤ 940
    · exact chk_sound 4 W4 921 940 c4_30.down n (by omega) h30
    by_cases h31 : n ≤ 960
    · exact chk_sound 4 W4 941 960 c4_31.down n (by omega) h31
    by_cases h32 : n ≤ 980
    · exact chk_sound 4 W4 961 980 c4_32.down n (by omega) h32
    by_cases h33 : n ≤ 1000
    · exact chk_sound 4 W4 981 1000 c4_33.down n (by omega) h33
    by_cases h34 : n ≤ 1020
    · exact chk_sound 4 W4 1001 1020 c4_34.down n (by omega) h34
    by_cases h35 : n ≤ 1040
    · exact chk_sound 4 W4 1021 1040 c4_35.down n (by omega) h35
    by_cases h36 : n ≤ 1060
    · exact chk_sound 4 W4 1041 1060 c4_36.down n (by omega) h36
    by_cases h37 : n ≤ 1080
    · exact chk_sound 4 W4 1061 1080 c4_37.down n (by omega) h37
    by_cases h38 : n ≤ 1100
    · exact chk_sound 4 W4 1081 1100 c4_38.down n (by omega) h38
    by_cases h39 : n ≤ 1120
    · exact chk_sound 4 W4 1101 1120 c4_39.down n (by omega) h39
    by_cases h40 : n ≤ 1140
    · exact chk_sound 4 W4 1121 1140 c4_40.down n (by omega) h40
    by_cases h41 : n ≤ 1160
    · exact chk_sound 4 W4 1141 1160 c4_41.down n (by omega) h41
    by_cases h42 : n ≤ 1180
    · exact chk_sound 4 W4 1161 1180 c4_42.down n (by omega) h42
    by_cases h43 : n ≤ 1200
    · exact chk_sound 4 W4 1181 1200 c4_43.down n (by omega) h43
    by_cases h44 : n ≤ 1220
    · exact chk_sound 4 W4 1201 1220 c4_44.down n (by omega) h44
    by_cases h45 : n ≤ 1240
    · exact chk_sound 4 W4 1221 1240 c4_45.down n (by omega) h45
    by_cases h46 : n ≤ 1260
    · exact chk_sound 4 W4 1241 1260 c4_46.down n (by omega) h46
    by_cases h47 : n ≤ 1280
    · exact chk_sound 4 W4 1261 1280 c4_47.down n (by omega) h47
    by_cases h48 : n ≤ 1300
    · exact chk_sound 4 W4 1281 1300 c4_48.down n (by omega) h48
    by_cases h49 : n ≤ 1320
    · exact chk_sound 4 W4 1301 1320 c4_49.down n (by omega) h49
    by_cases h50 : n ≤ 1340
    · exact chk_sound 4 W4 1321 1340 c4_50.down n (by omega) h50
    by_cases h51 : n ≤ 1360
    · exact chk_sound 4 W4 1341 1360 c4_51.down n (by omega) h51
    by_cases h52 : n ≤ 1380
    · exact chk_sound 4 W4 1361 1380 c4_52.down n (by omega) h52
    by_cases h53 : n ≤ 1400
    · exact chk_sound 4 W4 1381 1400 c4_53.down n (by omega) h53
    by_cases h54 : n ≤ 1420
    · exact chk_sound 4 W4 1401 1420 c4_54.down n (by omega) h54
    by_cases h55 : n ≤ 1440
    · exact chk_sound 4 W4 1421 1440 c4_55.down n (by omega) h55
    by_cases h56 : n ≤ 1460
    · exact chk_sound 4 W4 1441 1460 c4_56.down n (by omega) h56
    by_cases h57 : n ≤ 1480
    · exact chk_sound 4 W4 1461 1480 c4_57.down n (by omega) h57
    · exact chk_sound 4 W4 1481 1500 c4_58.down n (by omega) (by omega)
  · intro n hlo hhi
    by_cases h0 : n ≤ 340
    · exact chk_sound 3 W3 321 340 c3_0.down n (by omega) h0
    by_cases h1 : n ≤ 360
    · exact chk_sound 3 W3 341 360 c3_1.down n (by omega) h1
    by_cases h2 : n ≤ 380
    · exact chk_sound 3 W3 361 380 c3_2.down n (by omega) h2
    by_cases h3 : n ≤ 400
    · exact chk_sound 3 W3 381 400 c3_3.down n (by omega) h3
    by_cases h4 : n ≤ 420
    · exact chk_sound 3 W3 401 420 c3_4.down n (by omega) h4
    by_cases h5 : n ≤ 440
    · exact chk_sound 3 W3 421 440 c3_5.down n (by omega) h5
    by_cases h6 : n ≤ 460
    · exact chk_sound 3 W3 441 460 c3_6.down n (by omega) h6
    by_cases h7 : n ≤ 480
    · exact chk_sound 3 W3 461 480 c3_7.down n (by omega) h7
    by_cases h8 : n ≤ 500
    · exact chk_sound 3 W3 481 500 c3_8.down n (by omega) h8
    by_cases h9 : n ≤ 520
    · exact chk_sound 3 W3 501 520 c3_9.down n (by omega) h9
    by_cases h10 : n ≤ 540
    · exact chk_sound 3 W3 521 540 c3_10.down n (by omega) h10
    by_cases h11 : n ≤ 560
    · exact chk_sound 3 W3 541 560 c3_11.down n (by omega) h11
    by_cases h12 : n ≤ 580
    · exact chk_sound 3 W3 561 580 c3_12.down n (by omega) h12
    by_cases h13 : n ≤ 600
    · exact chk_sound 3 W3 581 600 c3_13.down n (by omega) h13
    by_cases h14 : n ≤ 620
    · exact chk_sound 3 W3 601 620 c3_14.down n (by omega) h14
    by_cases h15 : n ≤ 640
    · exact chk_sound 3 W3 621 640 c3_15.down n (by omega) h15
    by_cases h16 : n ≤ 660
    · exact chk_sound 3 W3 641 660 c3_16.down n (by omega) h16
    by_cases h17 : n ≤ 680
    · exact chk_sound 3 W3 661 680 c3_17.down n (by omega) h17
    by_cases h18 : n ≤ 700
    · exact chk_sound 3 W3 681 700 c3_18.down n (by omega) h18
    by_cases h19 : n ≤ 720
    · exact chk_sound 3 W3 701 720 c3_19.down n (by omega) h19
    by_cases h20 : n ≤ 740
    · exact chk_sound 3 W3 721 740 c3_20.down n (by omega) h20
    by_cases h21 : n ≤ 760
    · exact chk_sound 3 W3 741 760 c3_21.down n (by omega) h21
    by_cases h22 : n ≤ 780
    · exact chk_sound 3 W3 761 780 c3_22.down n (by omega) h22
    by_cases h23 : n ≤ 800
    · exact chk_sound 3 W3 781 800 c3_23.down n (by omega) h23
    by_cases h24 : n ≤ 820
    · exact chk_sound 3 W3 801 820 c3_24.down n (by omega) h24
    by_cases h25 : n ≤ 840
    · exact chk_sound 3 W3 821 840 c3_25.down n (by omega) h25
    by_cases h26 : n ≤ 860
    · exact chk_sound 3 W3 841 860 c3_26.down n (by omega) h26
    by_cases h27 : n ≤ 880
    · exact chk_sound 3 W3 861 880 c3_27.down n (by omega) h27
    by_cases h28 : n ≤ 900
    · exact chk_sound 3 W3 881 900 c3_28.down n (by omega) h28
    by_cases h29 : n ≤ 920
    · exact chk_sound 3 W3 901 920 c3_29.down n (by omega) h29
    by_cases h30 : n ≤ 940
    · exact chk_sound 3 W3 921 940 c3_30.down n (by omega) h30
    by_cases h31 : n ≤ 960
    · exact chk_sound 3 W3 941 960 c3_31.down n (by omega) h31
    by_cases h32 : n ≤ 980
    · exact chk_sound 3 W3 961 980 c3_32.down n (by omega) h32
    by_cases h33 : n ≤ 1000
    · exact chk_sound 3 W3 981 1000 c3_33.down n (by omega) h33
    by_cases h34 : n ≤ 1020
    · exact chk_sound 3 W3 1001 1020 c3_34.down n (by omega) h34
    by_cases h35 : n ≤ 1040
    · exact chk_sound 3 W3 1021 1040 c3_35.down n (by omega) h35
    by_cases h36 : n ≤ 1060
    · exact chk_sound 3 W3 1041 1060 c3_36.down n (by omega) h36
    by_cases h37 : n ≤ 1080
    · exact chk_sound 3 W3 1061 1080 c3_37.down n (by omega) h37
    by_cases h38 : n ≤ 1100
    · exact chk_sound 3 W3 1081 1100 c3_38.down n (by omega) h38
    by_cases h39 : n ≤ 1120
    · exact chk_sound 3 W3 1101 1120 c3_39.down n (by omega) h39
    by_cases h40 : n ≤ 1140
    · exact chk_sound 3 W3 1121 1140 c3_40.down n (by omega) h40
    by_cases h41 : n ≤ 1160
    · exact chk_sound 3 W3 1141 1160 c3_41.down n (by omega) h41
    by_cases h42 : n ≤ 1180
    · exact chk_sound 3 W3 1161 1180 c3_42.down n (by omega) h42
    by_cases h43 : n ≤ 1200
    · exact chk_sound 3 W3 1181 1200 c3_43.down n (by omega) h43
    by_cases h44 : n ≤ 1220
    · exact chk_sound 3 W3 1201 1220 c3_44.down n (by omega) h44
    by_cases h45 : n ≤ 1240
    · exact chk_sound 3 W3 1221 1240 c3_45.down n (by omega) h45
    by_cases h46 : n ≤ 1260
    · exact chk_sound 3 W3 1241 1260 c3_46.down n (by omega) h46
    by_cases h47 : n ≤ 1280
    · exact chk_sound 3 W3 1261 1280 c3_47.down n (by omega) h47
    by_cases h48 : n ≤ 1300
    · exact chk_sound 3 W3 1281 1300 c3_48.down n (by omega) h48
    by_cases h49 : n ≤ 1320
    · exact chk_sound 3 W3 1301 1320 c3_49.down n (by omega) h49
    by_cases h50 : n ≤ 1340
    · exact chk_sound 3 W3 1321 1340 c3_50.down n (by omega) h50
    by_cases h51 : n ≤ 1360
    · exact chk_sound 3 W3 1341 1360 c3_51.down n (by omega) h51
    by_cases h52 : n ≤ 1380
    · exact chk_sound 3 W3 1361 1380 c3_52.down n (by omega) h52
    by_cases h53 : n ≤ 1400
    · exact chk_sound 3 W3 1381 1400 c3_53.down n (by omega) h53
    by_cases h54 : n ≤ 1420
    · exact chk_sound 3 W3 1401 1420 c3_54.down n (by omega) h54
    by_cases h55 : n ≤ 1440
    · exact chk_sound 3 W3 1421 1440 c3_55.down n (by omega) h55
    by_cases h56 : n ≤ 1460
    · exact chk_sound 3 W3 1441 1460 c3_56.down n (by omega) h56
    by_cases h57 : n ≤ 1480
    · exact chk_sound 3 W3 1461 1480 c3_57.down n (by omega) h57
    · exact chk_sound 3 W3 1481 1500 c3_58.down n (by omega) (by omega)
