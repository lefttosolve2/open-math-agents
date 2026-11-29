import Mathlib

/-!
# A109732: the `3x - 1` reachability question

Source: https://oeis.org/A109732

The OEIS entry asks whether every odd number occurs in the sieve sequence
starting at `1` with rules `k -> 2k + 1` and `3k -> k`.  Max Alekseyev's
comment records an equivalent formulation: can every positive integer be
transformed into `1` by using the maps `n -> n/2` when `n` is even and
`n -> 3n - 1` in some order?  The relation below states those two moves.
-/

namespace OMA.S_oeis_a109732

/-- One permitted move in Alekseyev's equivalent formulation. -/
def step (n m : ℕ) : Prop :=
  (Even n ∧ m = n / 2) ∨ m + 1 = 3 * n

/-- Every positive integer reaches `1` using the two permitted maps. -/
theorem main : ∀ n : ℕ, 0 < n → Relation.ReflTransGen step n 1 := by
  sorry

end OMA.S_oeis_a109732
