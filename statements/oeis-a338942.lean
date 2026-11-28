import Mathlib

/-!
# OEIS A338942: a(n) is present in 3 a(n+1)

Source: https://oeis.org/A338942 (Eric Angelini and Carole Dubois, Nov 17 2020).
Conjecture (Jason Yuen, Dec 22 2024): for n >= 222, a(n) = 100 a(n-16).

A338942 is the lexicographically earliest sequence of distinct positive terms such that a(n) is
present in 3 a(n+1), i.e. the decimal digits of a(n) appear as a block of consecutive digits of
3 a(n+1). Every term has infinitely many admissible successors, so the greedy construction never
gets stuck and produces the lexicographically earliest such sequence: a(1) = 1, and a(n+1) is the
least positive integer not used so far whose triple contains a(n).

Conventions:
- `Nat.digits 10` lists the digits from the least significant one. Being a block of consecutive
  digits does not depend on the reading direction, so presence is `List.IsInfix` of digit lists.
- `terms n` is the list of the first `n` terms and `a n` is its last entry; offset 1.
-/

namespace OMA.S_oeis_a338942

/-- `x` is present in `y`: the decimal digits of `x` form a block of consecutive digits of `y`. -/
def PresentIn (x y : ℕ) : Prop := Nat.digits 10 x <:+: Nat.digits 10 y

/-- The first `n` terms of A338942, in order. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 =>
    let prev := terms (n + 1)
    prev ++ [sInf {m : ℕ | 0 < m ∧ m ∉ prev ∧ PresentIn (prev.getLastD 0) (3 * m)}]

/-- A338942(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getLastD 0

/-- Jason Yuen's conjecture: from the 222nd term on, each term is 100 times the term 16 places
earlier. -/
theorem main : ∀ n : ℕ, 222 ≤ n → a n = 100 * a (n - 16) := by
  sorry

end OMA.S_oeis_a338942
