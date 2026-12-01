import Mathlib

/-!
# OEIS A131396 and A131397

Source: https://oeis.org/A131396 and https://oeis.org/A131397.
The source asks for an implication assuming that A131394 enumerates ℤ bijectively.
Its author records at https://oeis.org/A131393 that the generating program was lost.
We retain every published value of A131394 and leave its continuation as a parameter.
The implication then applies in particular to the intended continuation.

Positions are zero-based here. This is precisely the one-based position minus one
used by both derived sequences. Their common ambient set for complementation is
the positive integers, since the first entry of A131394 is zero.
-/

namespace OMA.S_oeis_a131396

/-- The published table at https://oeis.org/A131394/b131394.txt. -/
def published : List ℤ :=
  [0, 1, 2, -1, 3, 4, -2, -3, 6, -4, 5, 7, -5, 8, -6, -7, 9, 10, -8, 11,
   -10, 12, -9, -11, 13, 14, -13, 15, -12, -15, 17, 16, -14, -17, 18, 19,
   -16, 20, -19, 21, -23, 22, -18, 23, -20, -21, 24, -22, 25, 26, -24, 27,
   -26, 28, -25, -27, 32, 29, -28, 30, -29, 31, -37, 34, -36, 33, -39, 35, -33]

def difference (tail : ℕ → ℤ) (i : ℕ) : ℤ :=
  published[i]?.getD (tail (i - published.length))

noncomputable def positivePositions (d : ℕ → ℤ) : ℕ → ℕ := Nat.nth (fun i => 0 < d i)
noncomputable def negativePositions (d : ℕ → ℤ) : ℕ → ℕ := Nat.nth (fun i => d i < 0)

theorem main : ∀ tail : ℕ → ℤ, Function.Bijective (difference tail) →
    Set.range (positivePositions (difference tail)) =
      Set.Ioi 0 \ Set.range (negativePositions (difference tail)) := by
  sorry

end OMA.S_oeis_a131396

