import Mathlib

/-!
# Codistal subgroups of locally compact groups

Source: https://mathoverflow.net/questions/252506 (Colin Reid, CC BY-SA 3.0).
Credit: @jeremyfo

The source: let `G` be a topological group and `H` a closed subgroup. Say `H` is codistal in `G`
if the translation action of `G` on the coset space `G/H` is distal (meaning that no non-diagonal
orbit of `G` on `G/H × G/H` has an accumulation point on the diagonal). [...] Suppose `G` is a
locally compact group and `H` is a codistal subgroup of `G`. When does it happen that the action
of `H` on `G/H` has small invariant neighbourhoods, in other words, `{HUH/H | U ∈ 𝒰}` is a base of
neighbourhoods of the trivial coset in `G/H` (`𝒰` a basis of identity neighbourhoods of `G`)?
[...] All the examples I know of [...] still satisfy the stronger condition that `H` has small
invariant neighbourhoods on `G/H`, but I suspect this is not true in general.

`main` states that it always happens: for every codistal closed subgroup `H` of a locally compact
group `G`, the sets `HUH/H`, `U` an identity neighbourhood, form a neighbourhood base of the
trivial coset. The author suspects this fails in general; a counterexample is a proof of the
negation of `main`.

Reading choices, where the source leaves something implicit:
* A locally compact group is a Hausdorff topological group that is a locally compact space.
* `G/H` is the space of left cosets `gH` (Mathlib's `G ⧸ H`) with the quotient topology, and `G`
  acts by left translation, as in the source's `HUH/H`.
* Codistal is the source's definition (distality of the action), not Keynes's characterisation
  `⋂_U HUH = H` quoted in the source: for `a ≠ b` in `G/H`, no point `(c, c)` of the diagonal is
  in the closure of the orbit `{(g • a, g • b)}`. As `g • a ≠ g • b`, the orbit misses the
  diagonal, so a diagonal point in its closure is the same as an accumulation point there.
* "A base of neighbourhoods" is Mathlib's `Filter.HasBasis`, indexed by all identity
  neighbourhoods `U` of `G`; using a basis `𝒰` of them instead gives the same condition, since
  `U ↦ HUH/H` is monotone.

Status in the source thread (checked 2026-12-07): no answers; the comments (the author, YCor)
discuss `n`-tuple variants and examples without settling the question.

Not stated here: the source's other questions (whether the property was studied under another
name, the `n`-distal variants from the comments) and the compact `G/H` case, which the author
believes is positive.
-/

namespace OMA.S_mo_252506

open Pointwise Topology

universe u

/-- The closed subgroup `H` is codistal in `G`: the translation action of `G` on `G ⧸ H` is
distal, i.e. no orbit of a pair of distinct cosets in `G ⧸ H × G ⧸ H` comes arbitrarily close to
a point of the diagonal. -/
def IsCodistal {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  ∀ a b : G ⧸ H, a ≠ b → ∀ c : G ⧸ H,
    (c, c) ∉ closure (Set.range fun g : G => (g • a, g • b))

theorem main :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] (H : Subgroup G),
      IsClosed (H : Set G) → IsCodistal H →
        (𝓝 (QuotientGroup.mk 1 : G ⧸ H)).HasBasis (fun U : Set G => U ∈ 𝓝 (1 : G))
          (fun U => QuotientGroup.mk '' ((H : Set G) * U * (H : Set G))) := by
  sorry

end OMA.S_mo_252506
