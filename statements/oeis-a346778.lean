import Mathlib

/-!
# OEIS A346778

Least k >= 1 such that {b(1), ..., b(k)} = {n, n-1, ..., n-k+1} and b(k+1) = n-k where b(1..n) is
row n of A088643, or k = 0 if no such k >= 1 exists.

Conjecture (M. F. Hasler): a(n) <= n - 1.
-/

namespace OMA.S_oeis_a346778

def go : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, last, avail =>
    match avail.find? (fun m => decide (Nat.Prime (last + m))) with
    | none => []
    | some m => m :: go f m (avail.erase m)

def row (n : ℕ) : List ℕ := n :: go (n - 1) n (List.range' 1 (n - 1)).reverse

def a (n : ℕ) : ℕ :=
  ((List.range' 1 (row n).length).find? (fun k =>
    decide (((row n).take k).toFinset = Finset.Icc (n - k + 1) n ∧
      (row n)[k]? = some (n - k)))).getD 0

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≤ n - 1 := by
  sorry

end OMA.S_oeis_a346778
