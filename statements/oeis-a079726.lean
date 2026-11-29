import Mathlib

/-!
# OEIS A079726: a parity-constrained sequence driven by the Kolakoski sequence

Source: https://oeis.org/A079726
-- Credit: @max-otc

a(1) = 1, and a(n) is the smallest integer > a(n-1) whose parity is prescribed by k(n), the
n-th term of the Kolakoski sequence (A000002). The conjecture is that a(n) is asymptotic to
(4/3) n.

Note on the parity rule: the source text says "a(n) is even if k(n)=1, a(n) is odd if k(n)=2".
This contradicts the listed data 1,2,4,5,7,8,9,10,12,13,... (for example, k(2) = 2 but
a(2) = 2). The data follow the opposite rule: a(n) is odd if k(n) = 1 and even if k(n) = 2,
that is, a(n) ≡ k(n) (mod 2). The definition below follows the data.

Conventions: offset 1 for both sequences; the value `a 0 = 0` is a placeholder and does not
affect the asymptotic claim. The Kolakoski sequence is the sequence over {1, 2}, beginning
1, 2, 2, whose n-th term is the length of its n-th run. `kolList m` is a finite prefix of it,
of length at least `m + 3`. It starts from [1, 2, 2], and step `m + 1` appends the run whose
length is the entry at 0-based index `m + 2`, using the symbol other than the current last one.
`~` is `Asymptotics.IsEquivalent` along `Filter.atTop`.
-/

namespace OMA.S_oeis_a079726

/-- Finite prefixes of the Kolakoski sequence A000002. -/
def kolList : ℕ → List ℕ
  | 0 => [1, 2, 2]
  | m + 1 =>
    let s := kolList m
    s ++ List.replicate (s.getD (m + 2) 0) (3 - s.getLastD 0)

/-- k(n): the n-th term of the Kolakoski sequence A000002, for n ≥ 1. -/
def k (n : ℕ) : ℕ := (kolList n).getD (n - 1) 0

/-- A079726(n): a(1) = 1, and a(n) is the smallest integer > a(n-1) with a(n) ≡ k(n) (mod 2).
This is a(n-1) + 1 if that has the required parity, and a(n-1) + 2 otherwise. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => if (a (n + 1) + 1) % 2 = k (n + 2) % 2 then a (n + 1) + 1 else a (n + 1) + 2

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (4 / 3 : ℝ) * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a079726
