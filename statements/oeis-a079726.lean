import Mathlib

/-!
# A079726: a(1)=1, a(n) is the smallest integer > a(n-1) such that a(n) is even if k(n)=1, a(n) is odd if k(n)=2, where k(n) denotes the n-th term of the Kolakoski sequence (A000002).

Source: https://oeis.org/A079726
Credit: @Jakeybakeypants

Conjecture in the entry: `a(n)` is asymptotic to `(4/3) * n`.

Conventions:
* `k` is the Kolakoski sequence A000002 with offset 1: `1, 2, 2, 1, 1, 2, 1, 2, 2, 1, ...`, the
  sequence of `1`s and `2`s starting with `1` that equals its own sequence of run lengths.
* The data `1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16, ...` and the worked example of the entry
  (`a(2) = 2`, `a(3) = 4`, `a(4) = 5`, with `k(2) = k(3) = 2` and `k(4) = 1`) show that `a(n)`
  is even when `k(n) = 2` and odd when `k(n) = 1`, that is, `a(n)` has the parity of `k(n)`;
  the two parities are interchanged in the wording of the name. The definition below follows
  the data and the example: `a(1) = 1` and `a(n)` is the smallest integer `> a(n-1)` with the
  same parity as `k(n)`, so `a(n)` is `a(n-1) + 1` or `a(n-1) + 2`.
* The claim is stated as `a(n) / n` tends to `4/3`.
-/

namespace OMA.S_oeis_a079726

/-- Prefixes of the Kolakoski sequence: start with `[1, 2, 2]` (runs number 0 and 1); step `m`
appends run number `m + 2`, whose value is `1` when `m` is even and `2` when `m` is odd and whose
length is the entry with 0-based index `m + 2`. -/
def build : ℕ → List ℕ
  | 0 => [1, 2, 2]
  | m + 1 => build m ++ List.replicate ((build m).getD (m + 2) 0) ((m + 2) % 2 + 1)

/-- The Kolakoski sequence A000002 with offset 1 (the value at `0` is a junk value). -/
def k (n : ℕ) : ℕ := (build n).getD (n - 1) 0

/-- A079726 with offset 1 (`a 0 = 0` is a junk value chosen so that `a 1 = 1`). -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (a n + 1) % 2 = k (n + 1) % 2 then a n + 1 else a n + 2

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds (4 / 3 : ℝ)) := by
  sorry

end OMA.S_oeis_a079726
