import Mathlib

/-!
# Happy ending problem – Why not a proof by induction?

Source: https://mathoverflow.net/questions/396018
Credit: @zhoubobby

The question looks for an inductive attack on the Erdős–Szekeres conjecture, which it states as:
the smallest number of points for which any general position arrangement (in the plane) contains
a convex subset of `n` points is `2^(n-2) + 1`. The question about a proof method is not itself a
mathematical claim, so we formalize the conjecture the question is about, as stated there.

Conventions:
* Points live in the plane `ℝ × ℝ`; an arrangement is a finite set `S` of points.
* General position: no three distinct points of `S` are collinear.
* A finite set `T` is in convex position (a "convex subset") when no point of `T` lies in the
  convex hull of the other points of `T`.
* `main` says: for every `n ≥ 3` (the asker's base case is `n = 3`), `2^(n-2) + 1` is the least
  `N` such that every general position set of `N` points contains `n` points in convex position.
-/

namespace OMA.S_mo_396018

/-- No three distinct points of `S` are collinear. -/
def InGeneralPosition (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ))

/-- No point of `T` lies in the convex hull of the remaining points of `T`. -/
def InConvexPosition (T : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ T, p ∉ convexHull ℝ ((T.erase p : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))

/-- `N` points always suffice: every general position set of `N` points has `n` points in
convex position. -/
def Suffices (n N : ℕ) : Prop :=
  ∀ S : Finset (ℝ × ℝ), S.card = N → InGeneralPosition S →
    ∃ T ⊆ S, T.card = n ∧ InConvexPosition T

theorem main : ∀ n : ℕ, 3 ≤ n → IsLeast {N : ℕ | Suffices n N} (2 ^ (n - 2) + 1) := by
  sorry

end OMA.S_mo_396018
