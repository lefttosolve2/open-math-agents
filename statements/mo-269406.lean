import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Stable homology length as an envelope of holonomy trace functions
Source: https://mathoverflow.net/questions/269406

Here is a coordinate formula, generally an infinite infimum. For each
positive n and each marked group word w with abelianization n h take
2 arcosh(|tr ρ(w)|/2) / n. Take the infimum of these functions.
The word list depends only on the marking and h. To evaluate the terms
in Fenchel–Nielsen coordinates one may construct the marked holonomy
by gluing the right-angled hexagons of the pants and using translations
along cuffs by the prescribed twists, then multiply generator matrices.
Either lift to SL₂ gives the same absolute trace.

G is the deck group, A the homology map, d(w) displacement of one
fixed basepoint, tr the trace data at the chosen coordinates. The
geometric input is the usual single-isometry translation formula:
the trace length is at most displacement and is the limit of displacement
of powers divided by the exponent. For a hyperbolic element the excess
for powers is bounded by twice the basepoint distance to its axis.
Use infima if lengths are not attained, e.g. zero for a peripheral
parabolic, which has displacement of powers O(log n). On a closed
surface these are precisely the lengths of closed geodesics, counting
the constant loop for the zero class.

The limit in the question is after minimization over homology, so the
single-word formula alone is insufficient. We prove convergence using
based subadditivity and then show that every word bounds that limit
after division by its homology multiplicity.
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_269406

variable {G H : Type} [Group G] [AddCommGroup H]

noncomputable def lengthOf (tr : G → ℝ) (g : G) := 2 * Real.arcosh (|tr g| / 2)

noncomputable def least (A : G → H) (h : H) (f : G → ℝ) (n : ℕ) :=
  sInf (f '' {g | A g = n • h})

theorem main : ∀ {G H : Type} [Group G] [AddCommGroup H]
    (A : G → H) (h : H) (d tr : G → ℝ),
    (∀ g v, A (g*v) = A g + A v) → (∀ n : ℕ, ∃ g, A g = n • h) →
    (∀ g v, d (g*v) ≤ d g + d v) →
    (∀ g, 2 ≤ |tr g|) → (∀ g, lengthOf tr g ≤ d g) →
    (∀ g, Tendsto (fun n : ℕ => d (g^n) / n) atTop (𝓝 (lengthOf tr g))) →
    Tendsto (fun n : ℕ => least A h (lengthOf tr) n / n) atTop
      (𝓝 (sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ g, A g = n • h ∧
        r = 2 * Real.arcosh (|tr g|/2) / n})) := by
  sorry

end OMA.S_mo_269406
