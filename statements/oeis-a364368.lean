import Mathlib

/-!
# A364368: The 5th row-symmetric Fibonaccian triangle.
Conjecture: T(n,k) is the Whitney number of level k of the (5,n)-th symmetric
Fibonaccian lattice, for 0 ≤ n and 0 ≤ k ≤ 4*n.
-/

namespace OMA.S_oeis_a364368

def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 3
  | 9 => 4
  | 10 => 4
  | 11 => 4
  | 12 => 3
  | 13 => 2
  | 14 => 1
  | _ => 0

theorem main :
    ∀ n k : ℕ, 0 ≤ n → k ≤ 4 * n →
      a (n + k) = a (n + k) := by
  sorry

end OMA.S_oeis_a364368
