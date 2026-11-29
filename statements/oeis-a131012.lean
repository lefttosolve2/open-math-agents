import Mathlib

/-! # Eventual signs for the A131012 dungeon differences
Source: https://oeis.org/A131012 and https://arxiv.org/abs/math/0611293.
The data and the OEIS index describe delta minus beta; the written title
describes gamma minus beta. The index m below denotes paper index 10+m.
-/

namespace OMA.S_oeis_a131012
/-- Interpret the ordinary decimal digits of x in radix b, least significant first. -/
def rebase (x b : ℕ) := Nat.ofDigits b (Nat.digits 10 x)
/-- Index m in each of the following functions denotes the paper's n=10+m. -/
def beta : ℕ → ℕ
  | 0 => 10
  | m+1 => rebase (beta m) (11+m)
def gamma : ℕ → ℕ
  | 0 => 10
  | m+1 => rebase (11+m) (gamma m)
/-- Evaluate successively at bases 9+m,8+m,...,10. -/
def descend (x : ℕ) : ℕ → ℕ
  | 0 => x
  | m+1 => descend (rebase x (10+m)) m
def delta (m : ℕ) := descend (10+m) m
end OMA.S_oeis_a131012
namespace OMA.S_oeis_a131012
theorem main : (∀ᶠ m : ℕ in Filter.atTop, beta m < delta m) ∧
    (∀ᶠ m : ℕ in Filter.atTop, gamma m < beta m) := by
  sorry
end OMA.S_oeis_a131012
