import Mathlib

/-!
# A160469: The left hand column of the triangle A160468.

Source: https://oeis.org/A160469
Entry author: Johannes W. Meijer, May 24 2009.

Formalized claim (the conjecture recorded in the entry's comments,
Johannes W. Meijer, May 24 2009):

  A160469(n) = A002430(n) * A089170(n - 1)     for every n >= 1

The entry notes: "The first difference occurs at a(12)." - the two sides
agree for n = 1, ..., 11 and split at n = 12, where a(12) = 17 * A002430(12).

Definitions (the entry's own formula lines, with the same conventions):

- `a n` is A160469(n) via Peter Luschny's formula (Nov 18 2026, on the
  entry): a(n) = A000111(2*n - 1) / 2^(2*(n - 1) - A000120(2*(n - 1))).
  `zigzag` is A000111, the Euler zigzag numbers: E(0) = E(1) = 1 and
  E(n + 1) = (1/2) * sum_{k = 0}^n C(n,k) * E(k) * E(n - k); `zigzagAux n`
  builds the list [E(0), ..., E(n)]. `popcount` is A000120, the binary
  digit sum.
- `a002430 n` is A002430(n) = numer((-1)^(n - 1) * 2^(2n) * (2^(2n) - 1) *
  B(2n) / (2n)!) (J. W. Meijer): `bernoulli` is Mathlib's Bernoulli number
  on the rationals and `.num` is `Rat.num`.
- `a089170 m` is A089170 at index m through its defining ratio of
  numerators: numer(2*B(2m)*(4^m - 1)/(2m)) / numer((4^m - 1)*B(2m)/(2m)!)
  for m >= 1 (the expression is singular at m = 0, where the OEIS lists
  a(0) = 1 separately). The ratio is integral per the OEIS data, so the
  quotient is taken in integer division on ℤ.

Conventions: A160469 is 1-indexed (OFFSET 1,3), hence the claim is
quantified over all n >= 1 - the largest domain on which every index the
formula names is meaningful (A089170(n - 1) then ranges over all indices
of A089170, whose first listed term is a(0) = 1).

Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.
-/

namespace OMA.S_oeis_a160469

/-- Binary digit sum A000120: `popcountAux m m` counts the 1-bits of `m`
within `m` halvings (the binary length of `m` is at most `m`). -/
def popcountAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => (k % 2) + popcountAux n (k / 2)

def popcount (m : ℕ) : ℕ := popcountAux m m

/-- The Euler zigzag numbers A000111: `zigzagAux n` is the list
[E(0), ..., E(n)] with E(0) = E(1) = 1 and
E(n + 1) = (1/2) * sum_{k = 0}^n C(n,k) * E(k) * E(n - k). -/
def zigzagAux : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let l := zigzagAux n
    l ++ [if n = 0 then 1 else ((List.range (n + 1)).map fun k =>
      n.choose k * (l.getD k 0) * (l.getD (n - k) 0)).sum / 2]

def zigzag (n : ℕ) : ℕ := (zigzagAux n).getD n 0

/-- A160469(n) = A000111(2*n - 1) / 2^(2*(n - 1) - A000120(2*(n - 1)))
(Luschny). -/
def a (n : ℕ) : ℤ :=
  (zigzag (2 * n - 1) : ℤ) / (2 : ℤ) ^ (2 * (n - 1) - popcount (2 * (n - 1)))

/-- A002430(n) = numer((-1)^(n - 1) * 2^(2n) * (2^(2n) - 1) * B(2n) / (2n)!). -/
def a002430 (n : ℕ) : ℤ :=
  ((-1 : ℚ) ^ (n - 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n)
    / (Nat.factorial (2 * n) : ℚ)).num

/-- The two numerator arguments of A089170's defining ratio of numerators. -/
def a089170num1 (m : ℕ) : ℤ :=
  (2 * bernoulli (2 * m) * (4 ^ m - 1) / (2 * m) : ℚ).num

def a089170num2 (m : ℕ) : ℤ :=
  (((4 ^ m - 1) * bernoulli (2 * m)) / (Nat.factorial (2 * m) : ℚ) : ℚ).num

/-- A089170(m): the displayed ratio of numerators for m >= 1, and the
listed initial term a(0) = 1. -/
def a089170 (m : ℕ) : ℤ := if m = 0 then 1 else a089170num1 m / a089170num2 m

/-- The conjecture A160469(n) = A002430(n) * A089170(n - 1) for every n >= 1.
The recorded first difference occurs at a(12). -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = a002430 n * a089170 (n - 1) := by
  sorry

end OMA.S_oeis_a160469
