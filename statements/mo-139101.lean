import Mathlib

/-!
# MathOverflow 139101: When do norm-continuous unitary representations separate points of a group?

Source: https://mathoverflow.net/questions/139101

A unitary representation `π : G →* (H →L[ℂ] H)` of a topological group `G` on a complex Hilbert
space `H` is norm-continuous when `π` is continuous for the operator norm topology on `H →L[ℂ] H`.
A topological group `G` is a SIN group (small invariant neighborhoods) if every neighborhood of
`1` contains a conjugation-invariant neighborhood of `1`, and is residually SIN if every
non-identity element `g ≠ 1` is separated from `1` by a quotient `G ⧸ N` by a closed normal
subgroup `N` such that `G ⧸ N` (with the quotient topology) is a SIN group.

`main` gives the exact criterion for locally compact Hausdorff groups: the norm-continuous unitary
representations of `G` separate points of `G` if and only if `G` is residually SIN; moreover, this
class strictly contains the locally compact SIN groups (witnessed by a non-SIN locally compact
Hausdorff group whose norm-continuous unitary representations separate points).
-/

namespace OMA.S_mo_139101

universe u

/-- A norm-continuous unitary representation of a topological group `G` on a complex Hilbert space
`H` is a continuous group homomorphism `π : G →* (H →L[ℂ] H)` (for the operator norm topology on
`H →L[ℂ] H`) such that every `π g` preserves the inner product (hence is unitary, since `π g⁻¹`
provides a two-sided inverse). -/
def IsNormContUnitaryRep (G : Type u) [Group G] [TopologicalSpace G]
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) : Prop :=
  Continuous π ∧ ∀ (g : G) (x y : H), inner ℂ (π g x) (π g y) = inner ℂ x y

/-- Norm-continuous unitary representations separate points of `G`. -/
def NormContUnitaryRepsSeparatePoints (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ g h : G, g ≠ h →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : G →* (H →L[ℂ] H)),
      IsNormContUnitaryRep G H π ∧ π g ≠ π h

/-- A topological group is a SIN (small invariant neighborhoods) group if every neighborhood of
`1` contains a conjugation-invariant neighborhood of `1`. -/
def IsSINGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ nhds (1 : G), ∃ V ∈ nhds (1 : G), V ⊆ U ∧ ∀ g : G, ∀ x ∈ V, g * x * g⁻¹ ∈ V

/-- A topological group `G` is residually SIN if every `g ≠ 1` lies outside some closed normal
subgroup `N` whose quotient group `G ⧸ N` (with the quotient topology) is a SIN group. -/
def IsResiduallySIN (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ g : G, g ≠ 1 →
    ∃ (N : Subgroup G) (_ : N.Normal), IsClosed (N : Set G) ∧ g ∉ N ∧ IsSINGroup (G ⧸ N)

/-- Exact criterion for MO 139101: for every locally compact Hausdorff topological group `G`,
norm-continuous unitary representations separate points of `G` if and only if `G` is residually
SIN; and this class is strictly larger than the locally compact SIN groups. -/
theorem main :
    (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [T2Space G] [LocallyCompactSpace G],
      NormContUnitaryRepsSeparatePoints G ↔ IsResiduallySIN G) ∧
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
        (_ : T2Space G) (_ : LocallyCompactSpace G),
      NormContUnitaryRepsSeparatePoints G ∧ ¬ IsSINGroup G) := by
  sorry

end OMA.S_mo_139101
