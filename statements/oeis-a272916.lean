import Mathlib

/-!
# A272916: Numbers that are a product of two Fibonacci (A000045) numbers or a product of two Lucas (A000032) numbers

Source: https://oeis.org/A272916 (its difference sequence: https://oeis.org/A272917)

Conjecture (Clark Kimberling, May 10 2016, comment section of A272916):
"Conjecture: if c and d are consecutive terms, then d - c is a term."

The same conjecture is recorded in A272917 ("Difference sequence of A272916") as "Conjecture:
every term belongs to A272916". The definitions `L`, `Mem`, `FProduct`, `Both` and
`ConsecutiveBoth` below are the ones of the merged statement `statements/oeis-a272917.lean`,
unchanged (`Consecutive`, which that file also defines but does not use, is left out).

Conventions and interpretation choices.
* The sequence is a set of positive integers listed in increasing order (offset 1, DATA
  1, 2, 3, ..., 13, 15, 16, 18, 21, 24, ...). `Both x` says that x is a term: x = F(i)*F(j) with
  i, j >= 1 (`FProduct`), or x = L(i)*L(j) with i, j >= 1 (`Mem`), where L(1) = 1, L(2) = 3,
  L(3) = 4, L(4) = 7, ...
* The indices start at 1 on both sides, following the DATA: 0 = F(0)*F(j) is not a term, and
  L(0) = 2 is not used as a factor: 14 = L(0)*L(4) and 22 = L(0)*L(5) are not products of two
  Fibonacci numbers and are absent from the DATA, although 14 = 2*7 would be a product of two
  Lucas numbers if L(0) were allowed. So "Lucas numbers" means L(1), L(2), ... here.
* `ConsecutiveBoth x y`: x < y are terms and no term lies strictly between them. The statement is
  the conjecture for all pairs of consecutive terms.

Data check (by `#eval` of a computable copy of `Both`, with indices up to 20): the integers x in
1..233 with `Both x` are exactly the 62 DATA terms of A272916.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a272916

/-- Lucas numbers in their conventional zero-based recurrence. -/
def L : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n+2 => L n + L (n+1)

/-- A product of two Lucas numbers with positive indices. -/
def Mem (x : ℤ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ x = L i * L j

/-- A product of two Fibonacci numbers with positive indices. -/
def FProduct (x : ℤ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ x = (Nat.fib i : ℤ) * (Nat.fib j : ℤ)

/-- `x` is a term of A272916. -/
def Both (x : ℤ) : Prop := Mem x ∨ FProduct x

/-- `x < y` are consecutive terms of A272916. -/
def ConsecutiveBoth (x y : ℤ) : Prop :=
  x<y ∧ Both x ∧ Both y ∧ ∀ z : ℤ, x<z → z<y → ¬Both z

/-- If c and d are consecutive terms, then d - c is a term. -/
theorem main : ∀ x y : ℤ, ConsecutiveBoth x y → Both (y-x) := by
  sorry

end OMA.S_oeis_a272916
