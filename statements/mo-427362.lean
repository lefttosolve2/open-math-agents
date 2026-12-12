import Mathlib

/-!
# Can every finitely presented group be realized as a fundamental group of a compact four-dimensional smooth submanifold $\mathbb{R}^4$?

Source: https://mathoverflow.net/questions/427362
Credit: @nlhoahiep

Question, as the source states it: "Is it true that the compact four-dimensional smooth
submanifolds of $\mathbb{R}^4$ are sufficient for realizing every finitely presented group as a
fundamental group?"

Conventions (standard readings, none stated otherwise in the source):
* The ambient space $\mathbb{R}^4$ is `E4 := EuclideanSpace ℝ (Fin 4)` with its standard Euclidean
  topology and smooth structure.
* Finitely presented is Mathlib's `Group.IsFinitelyPresented` (a surjection
  `FreeGroup (Fin n) →* G` whose kernel is the normal closure of a finite set). Every finitely
  presented group is countable, so quantifying over any universe `u` is equivalent to `Type`.
* A "compact four-dimensional smooth submanifold of $\mathbb{R}^4$" is an embedded compact
  codimension-0 $C^\infty$ submanifold with smooth boundary (as in the source's discussion of
  closures of tubular neighborhoods in $\mathbb{R}^5$; a compact boundaryless 4-submanifold of
  $\mathbb{R}^4$ would be empty). This is encoded by `IsSmoothSubmanifoldWithBoundary M`, requiring
  that every `x ∈ M` lies in the domain of an `OpenPartialHomeomorph E4 E4` that is $C^\infty$
  (`ContDiffOn ℝ ∞`) in both directions and maps `e.source ∩ M` onto
  `e.target ∩ {y : E4 | 0 ≤ y 0}` (covering both boundary points and interior points, where
  `e.target` may lie in `{y : E4 | 0 < y 0}`).
* `M : Set E4` carries the subspace topology and is required to be compact (`IsCompact M`) and
  connected (`IsConnected M`). Because a smooth 4-submanifold with boundary is locally
  path-connected, connectedness makes `FundamentalGroup M x` independent of the basepoint `x : M`
  up to isomorphism (`≃*`); passing to the connected component of `x` preserves compactness and the
  smooth submanifold-with-boundary condition, so requiring `IsConnected M` is equivalent to omitting
  it.

`main` states the positive answer.
-/

namespace OMA.S_mo_427362

open scoped ContDiff

universe u

/-- Four-dimensional Euclidean space $\mathbb{R}^4$. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- `M ⊆ ℝ⁴` is an embedded 4-dimensional $C^\infty$ submanifold with (possibly empty) smooth
boundary: every point of `M` has a $C^\infty$ ambient chart straightening `M` to the closed
half-space `{y : E4 | 0 ≤ y 0}`. -/
def IsSmoothSubmanifoldWithBoundary (M : Set E4) : Prop :=
  ∀ x ∈ M, ∃ e : OpenPartialHomeomorph E4 E4,
    x ∈ e.source ∧
    ContDiffOn ℝ ∞ e e.source ∧
    ContDiffOn ℝ ∞ e.symm e.target ∧
    e '' (e.source ∩ M) = e.target ∩ {y : E4 | 0 ≤ y 0}

theorem main :
    ∀ (G : Type u) [Group G], Group.IsFinitelyPresented G →
      ∃ (M : Set E4), IsCompact M ∧ IsConnected M ∧ IsSmoothSubmanifoldWithBoundary M ∧
        ∃ x : M, Nonempty (FundamentalGroup M x ≃* G) := by
  sorry

end OMA.S_mo_427362

