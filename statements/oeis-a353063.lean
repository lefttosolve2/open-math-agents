import Mathlib

/-!
# A353063: Irregular triangle T(n,k) read by rows: Coefficients for the ordinary generating function of A014682^n as sum of partial fractions

Source: https://oeis.org/A353063
Credit: @SirMacke

Formalizes the claim recorded in the comments of OEIS A353063 (Thomas Scheuerle, Apr 21 2022):
"The Collatz conjecture is true if for each k < 2^n-1, |T(n, 2^n-1 + k)| - (|T(n, k)| + 1)/2
reaches a value of <= 2 for some n big enough."

Conventions:
* `A` is A014682, the Collatz function: A(x) = x/2 if x is even, otherwise (3x+1)/2.
* `T n k` is the triangle of the entry, rows n >= 1, columns 1 <= k <= 2^n
  (rows 1, 1 / 1, 1, -3, 1 / -3, 1, 1, 1, 3, -3, -9, 1 / ...). It is defined by the recurrences of
  the entry's formula section, exactly as its MATLAB program evaluates them:
    T(1,1) = T(1,2) = 1,  T(n, 2k) = T(n-1, k),
    T(n, 2^(n-1) + j) = 3 * T(n-1, 2^(n-2) + m) * (-1)^f2   for odd j < 2^(n-1), where
        v = (3j+1)/2, m = v mod 2^(n-2), f = floor(v / 2^(n-2)), f2 = f - 1 if m = 0, else f,
    T(n, j) = -(2*(2-f)*|T(n-1, 2^(n-2) + m')| + |T(n-1, m')|) * signum(T(n, 2^(n-1) + j))
        for odd j < 2^(n-1), where m' = m, except m' = 2^(n-2) if m = 0.
  Values outside 1 <= k <= 2^n (and row 0) are junk and are not used by the statement.
  (Checked numerically against the data of the entry and against its defining partial-fraction
  expansion of the generating function of A014682^n - A014682^(n-1) for n <= 7.)
* In the source `2^n-1` in `k < 2^n-1` and `T(n, 2^n-1 + k)` means 2^(n-1): row n has 2^n entries
  and the entry splits it into the halves T(n, 1..2^(n-1)) and T(n, 2^(n-1)+1..2^n).
* The hypothesis is read as: for every k >= 1 there is an n with k < 2^(n-1) such that
  |T(n, 2^(n-1) + k)| - (|T(n, k)| + 1)/2 <= 2. (`2 ^ (n - 1)` uses natural subtraction, so
  k < 2^(n-1) with k >= 1 forces n >= 2.)
* The Collatz conjecture is stated for the same function A014682: every m >= 1 reaches 1.
-/

namespace OMA.S_oeis_a353063

/-- A014682, the Collatz function. -/
def A (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The triangle A353063, by the recurrences of the entry (as in its MATLAB program). -/
def T : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, _ => 1
  | (n + 2), k =>
    if k % 2 = 0 then T (n + 1) (k / 2)
    else
      let h : ℕ := 2 ^ n
      let j : ℕ := if 2 * h < k then k - 2 * h else k
      let v : ℕ := (3 * j + 1) / 2
      let m : ℕ := v % h
      let f : ℕ := v / h
      let s : ℤ := 3 * T (n + 1) (h + m) * (-1) ^ (if m = 0 then f - 1 else f)
      if 2 * h < k then s
      else
        let m' : ℕ := if m = 0 then h else m;
        -(2 * (2 - (f : ℤ)) * abs (T (n + 1) (h + m')) + abs (T (n + 1) m')) * Int.sign s

/-- The claim recorded in A353063. -/
theorem main :
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, k < 2 ^ (n - 1) ∧
      |T n (2 ^ (n - 1) + k)| - (|T n k| + 1) / 2 ≤ 2) →
    ∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, A^[i] m = 1 := by
  sorry

end OMA.S_oeis_a353063
