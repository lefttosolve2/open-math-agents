import Mathlib

/-!
# Numbers with many digit-disjoint factorizations

Source: https://mathoverflow.net/questions/504147
Credit: @marcusbuffett

Call m cute if m = a * b with a, b > 1 and a, b sharing none of their decimal digits, and let
the cuteness of m be the number of such factorizations, counted as unordered pairs a ≤ b.
The question asks whether there is a cutest number or whether cuteness is unbounded.

The statement: cuteness is unbounded, i.e. for every N some m has at least N unordered
factorizations m = a * b with 1 < a ≤ b whose decimal digit sets are disjoint.
-/

namespace OMA.S_mo_504147

theorem main : ∀ N : ℕ, ∃ m : ℕ, N ≤ ((Nat.divisorsAntidiagonal m).filter (fun p =>
    1 < p.1 ∧ p.1 ≤ p.2 ∧
      Disjoint (Nat.digits 10 p.1).toFinset (Nat.digits 10 p.2).toFinset)).card := by
  sorry

end OMA.S_mo_504147
