import Mathlib

/-!
# OEIS A353960: cardinality conjecture

Source: https://oeis.org/A353960
Credit: @max-otc

Claim: for every m ≥ 1, C(m) = A125057(m) + k, where C(m) is the number of occurrences of m in A353960
and k is the number of divisors d of m with 1 < d ≤ C(m/d).
Conventions: offset 1, a(1) = 1. A078709(x) is taken to be floor(x / d(x)); this reading matches the listed data but was not checked against the A078709 entry itself.
A125057(m) is the number of positive x with floor(x / d(x)) = m. C(m) is Set.ncard of the indices n ≥ 1 with a n = m.
Not stated here: the remark that all repeat-type occurrences come before all novel-type occurrences.
-/

namespace OMA.S_oeis_a353960

/-- Terms a(1..n+1) stored in reverse order (latest term first). A term that has occurred k > 1
times (counting itself) is followed by k times itself. A first occurrence x is followed by
floor(x / d(x)). -/
def seqList : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let l := seqList n
    let x := l.headD 0
    let k := l.count x
    (if 1 < k then k * x else x / (Nat.divisors x).card) :: l

/-- The sequence a(n), n ≥ 1. -/
def a (n : ℕ) : ℕ := (seqList (n - 1)).headD 0

/-- Number of occurrences of m in the sequence (indices n ≥ 1). -/
noncomputable def C (m : ℕ) : ℕ := Set.ncard {n : ℕ | 1 ≤ n ∧ a n = m}

/-- A125057(m): number of positive x with floor(x / d(x)) = m. -/
noncomputable def A125057 (m : ℕ) : ℕ :=
  Set.ncard {x : ℕ | 0 < x ∧ x / (Nat.divisors x).card = m}

theorem main : ∀ m : ℕ, 1 ≤ m →
    C m = A125057 m +
      ((Nat.divisors m).filter (fun d => 1 < d ∧ d ≤ C (m / d))).card := by
  sorry

end OMA.S_oeis_a353960
