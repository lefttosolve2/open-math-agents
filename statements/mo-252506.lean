import Mathlib

/-!
# Codistal subgroups of locally compact groups

Source: https://mathoverflow.net/questions/252506
Credit: @SirMacke

Source definitions: for a topological group `G` and a closed subgroup `H`, `H` is *codistal* in `G`
if the translation action of `G` on `G/H` is distal, meaning that no non-diagonal orbit of `G` on
`G/H × G/H` has an accumulation point on the diagonal. The action of `H` on `G/H` has *small
invariant neighbourhoods* if `{HUH/H | U ∈ 𝒰}` is a base of neighbourhoods of the trivial coset,
where `𝒰` is a base of identity neighbourhoods of `G`.

Source question: for `G` locally compact and `H` codistal, when does the action of `H` on `G/H` have
small invariant neighbourhoods? The author states: "All the examples I know of ... still satisfy the
stronger condition that `H` has small invariant neighbourhoods on `G/H`, but I suspect this is not
true in general." The question is open-ended ("when does it happen"); we state the author's
explicit conjecture: there is a locally compact group `G` with a codistal closed subgroup `H` whose
action on `G/H` does not have small invariant neighbourhoods. (A proof of `¬ main` would show
instead that codistal always implies small invariant neighbourhoods for locally compact groups.)

Conventions: "locally compact group" is a Hausdorff locally compact topological group. Since `HUH`
grows with `U`, ranging `U` over all identity neighbourhoods gives the same base as ranging it over
any base `𝒰`. Points of `G/H × G/H` on the orbit of a non-diagonal pair are never diagonal, so
"accumulation point on the diagonal" is the same as "a diagonal point in the orbit closure".
-/

open Set Filter Topology
open scoped Pointwise

namespace OMA.S_mo_252506

/-- `H` is codistal in `G`: the translation action of `G` on `G ⧸ H` is distal, i.e. for distinct
cosets `x ≠ y` the closure of the orbit `{(g • x, g • y) | g ∈ G}` in `G ⧸ H × G ⧸ H` contains no
diagonal point. -/
def IsCodistal {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  ∀ x y : G ⧸ H, x ≠ y → ∀ z : G ⧸ H,
    (z, z) ∉ closure (range fun g : G => (g • x, g • y))

/-- The action of `H` on `G ⧸ H` has small invariant neighbourhoods: the sets `HUH/H`, for `U` an
identity neighbourhood of `G`, form a base of neighbourhoods of the trivial coset. -/
def HasSmallInvariantNhds {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  (𝓝 (QuotientGroup.mk 1 : G ⧸ H)).HasBasis (fun U : Set G => U ∈ 𝓝 (1 : G))
    (fun U => (QuotientGroup.mk : G → G ⧸ H) '' ((H : Set G) * U * (H : Set G)))

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (H : Subgroup G),
      IsClosed (H : Set G) ∧ IsCodistal H ∧ ¬ HasSmallInvariantNhds H := by
  sorry

end OMA.S_mo_252506
