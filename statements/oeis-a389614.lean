import Mathlib

/-!
# OEIS A389614

`a(n) = 2*n^2 + 1 - (m*n - 3*m*(m+1)/2)`, where `m = floor(n/3)`.

A Tbar is a planar figure made of a distinguished point `C` (the center), an infinite line `L`
through `C`, and a semi-infinite line from `C` perpendicular to `L`. Let `M(n)` be the maximum
number of regions into which `n` Tbars divide the plane.

Conjecture (Cutler and Sloane, 2025; proved by Jonas Karlsson, see the OEIS entry):
`M(n) = a(n)` for all `n`.

Source: https://oeis.org/A389614

Statement fix: an earlier version stated `a n = <the defining formula of a n>`, which is true by
`rfl`. Here the regions are counted. A region is a connected component of the complement of the
union of the Tbars; the arrangement is arbitrary (any centers and directions).
-/

namespace OMA.S_oeis_a389614

/-- The OEIS formula, with `m = floor(n / 3)`. -/
def a (n : ℕ) : ℕ :=
  2 * n ^ 2 + 1 - ((n / 3) * n - 3 * (n / 3) * (n / 3 + 1) / 2)

/-- The Tbar with center `c` and angle `θ`: the whole line through `c` with direction
`(cos θ, sin θ)`, together with the closed ray from `c` in the perpendicular direction
`(-sin θ, cos θ)`. -/
def tbar (c : ℝ × ℝ) (θ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℝ, p = (c.1 + t * Real.cos θ, c.2 + t * Real.sin θ)} ∪
    {p | ∃ s : ℝ, 0 ≤ s ∧ p = (c.1 - s * Real.sin θ, c.2 + s * Real.cos θ)}

/-- `m` regions can be obtained with `n` Tbars: for some placement `T i = (center, angle)`, the
complement of the union of the Tbars has at least `m` connected components. -/
def Attainable (n m : ℕ) : Prop :=
  ∃ T : Fin n → (ℝ × ℝ) × ℝ,
    Nonempty (Fin m ↪ ConnectedComponents ↥((⋃ i, tbar (T i).1 (T i).2)ᶜ))

/-- The maximum number of regions formed by `n` Tbars is `a n`. -/
theorem main : ∀ n : ℕ, IsGreatest {m | Attainable n m} (a n) := by
  sorry

end OMA.S_oeis_a389614
