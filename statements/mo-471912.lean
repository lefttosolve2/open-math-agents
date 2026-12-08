import Mathlib

/-!
# Normal finite-index subgroups of a lattice avoiding a unit ball
Source: https://mathoverflow.net/questions/471912
The asker has a nilpotent group N with a left invariant metric and a lattice Gamma in N, and asks
for a normal subgroup Gamma' of Gamma with Gamma' meeting the unit ball around the identity only in
the identity (for abelian N one takes multiples of the generators, i.e. a finite index subgroup).
Claim below: for any group G with a left invariant proper metric which is nilpotent (this covers
connected simply connected nilpotent Lie groups with a left invariant Riemannian metric that is
complete), and any discrete finitely generated subgroup Gamma (lattices are such), there is a
NORMAL subgroup of FINITE INDEX in Gamma meeting the open unit ball around 1 only in 1.
The key input is that finitely generated nilpotent groups are residually finite (Hirsch/Mal'cev),
which is proved from scratch in the proof file.
-/

namespace OMA.S_mo_471912

theorem main : ∀ (G : Type) [Group G] [MetricSpace G] [ProperSpace G] [Group.IsNilpotent G],
    (∀ g x y : G, dist (g * x) (g * y) = dist x y) →
    ∀ (Γ : Subgroup G) [DiscreteTopology Γ], Γ.FG →
    ∃ Γ' : Subgroup Γ, Γ'.Normal ∧ Γ'.FiniteIndex ∧
      ∀ γ ∈ Γ', dist (γ : G) 1 < 1 → γ = 1 := by
  sorry

end OMA.S_mo_471912
