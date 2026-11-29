import Mathlib

/-!
# OEIS A330026: Gilbreath-type extensions of the first n primes

Source: https://oeis.org/A330026
Credit: Sudharsan Rajendiran

A330026(n) is the number of integers k > prime(n) such that all rows (after the initial row) of
the triangle of absolute differences of the (n+1)-tuple (prime(1), ..., prime(n), k) start with 1.
The entry conjectures that prime(n+1) is always between prime(n) + 2 and prime(n) + 2 * a(n). We
read between as inclusive (at n = 2 both bounds equal prime(3) = 5). For n = 1 the lower bound
fails trivially (prime(2) = 3 < 2 + 2), so we add the hypothesis n >= 2.

Conventions: the offset is 1 and prime(n) = `Nat.nth Nat.Prime (n - 1)`. The difference triangle of
a list is obtained by iterating `diffs`, which maps a list to the list of absolute differences of
consecutive entries; row r (r >= 1) of the triangle is `diffs^[r]`, and a row starts with 1 when its
head is 1. The rows after the initial one are rows 1..n.
-/

namespace OMA.S_oeis_a330026

/-- prime(n), the n-th prime (1-indexed). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The list of absolute differences of consecutive entries. -/
def diffs (l : List ℤ) : List ℤ := List.zipWith (fun x y => |y - x|) l l.tail

/-- The tuple (prime(1), ..., prime(n), k). -/
noncomputable def tuple (n k : ℕ) : List ℤ :=
  (List.range n).map (fun i => (Nat.nth Nat.Prime i : ℤ)) ++ [(k : ℤ)]

/-- A330026(n): the number of k > prime(n) such that rows 1..n of the difference triangle of
(prime(1), ..., prime(n), k) all start with 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {k : ℕ | prime n < k ∧
    ∀ r : ℕ, 1 ≤ r → r ≤ n → (diffs^[r] (tuple n k)).head? = some 1}

theorem main :
    ∀ n : ℕ, 2 ≤ n → prime n + 2 ≤ prime (n + 1) ∧ prime (n + 1) ≤ prime n + 2 * a n := by
  sorry

end OMA.S_oeis_a330026
