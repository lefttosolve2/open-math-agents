import Mathlib

/-!
# A099119: Conjectured greatest k such that S(k) = S(k-n), or 0 if no k is known, where S is the Kempner function A002034.

Source: https://oeis.org/A099119
Credit: @moopmopper

Comment in the entry: Numbers k up to 10^8 have been tested. Tutescu's conjecture is the case
n=1.

Conventions:
* `S` is the Kempner function A002034: `S k` is the least `m ≥ 1` with `k ∣ m!` (so `S 1 = 1`).
  It is only evaluated at arguments `≥ 1`; the value `S 0 = sInf ∅ = 0` is junk and unused.
* As in the entry's program, for a given `n ≥ 1` only `k > n` are considered, so that
  `k - n ≥ 1`.
* The entry lists `a(1), ..., a(22)` (offset 1):
  `0, 18, 48, 12, 20, 0, 112, 1800, 45, 90, 2475, 48, 5005, 140, 30, 24, 69632, 90, 235144, 60,
  750, 4950`. The conjecture is that every listed term is right: if `a(n) ≠ 0`, then `a(n)` is
  the greatest `k > n` with `S(k) = S(k - n)` (in particular there are only finitely many such
  `k`); if `a(n) = 0` ("no k is known", the cases `n = 1` and `n = 6`), then there is no `k > n`
  with `S(k) = S(k - n)`. For `n = 1` this is Tutescu's conjecture `S(k) ≠ S(k + 1)` for all
  `k ≥ 1`. `main` states this for all `22` listed terms.
* Sanity check: computing `S` from prime factorizations (checked against the definition for
  `k < 300`) and searching all `k ≤ 3 * 10^6` gives exactly the 22 listed terms as the greatest
  solutions, and no solution at all for `n = 1` and `n = 6`.
-/

namespace OMA.S_oeis_a099119

/-- The Kempner function A002034: the least `m ≥ 1` such that `k` divides `m!`. -/
noncomputable def S (k : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ k ∣ m.factorial}

/-- The terms `a(1), ..., a(22)` listed in the entry. -/
def listed : List ℕ :=
  [0, 18, 48, 12, 20, 0, 112, 1800, 45, 90, 2475, 48, 5005, 140, 30, 24, 69632, 90, 235144, 60,
    750, 4950]

/-- `a n` is the listed term `a(n)`, for `1 ≤ n ≤ 22`. -/
def a (n : ℕ) : ℕ := listed.getD (n - 1) 0

/-- Every listed term is correct: `a(n) = 0` means `S(k) ≠ S(k - n)` for all `k > n`, and
otherwise `a(n)` is the greatest `k > n` with `S(k) = S(k - n)`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → n ≤ 22 →
      (a n = 0 → ∀ k : ℕ, n < k → S k ≠ S (k - n)) ∧
      (a n ≠ 0 → IsGreatest {k : ℕ | n < k ∧ S k = S (k - n)} (a n)) := by
  sorry

end OMA.S_oeis_a099119
