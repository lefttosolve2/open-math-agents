import Mathlib

/-!
# Just-not-nilpotent-by-compact quotient of a locally compact group

Source: https://mathoverflow.net/questions/211501
Credit: @aysms

Question (as posed): a finitely generated group that is not virtually nilpotent has a quotient
that is just not virtually nilpotent (not virtually nilpotent, while every proper quotient is).
Does any compactly generated locally compact group `G` that is not nilpotent-by-compact have a
quotient `G/N` that is not nilpotent-by-compact, while every proper quotient of `G/N` is
nilpotent-by-compact?

Conventions.
* Locally compact groups are Hausdorff topological groups (`IsTopologicalGroup`, `T2Space`,
  `LocallyCompactSpace`); compactly generated means that some compact subset generates `G` as a
  group.
* Nilpotent-by-compact is the locally compact analogue of virtually nilpotent: there is a closed
  normal nilpotent subgroup with compact quotient. (Closedness is harmless: the closure of a
  normal nilpotent subgroup is again normal and nilpotent, and its quotient is still compact.)
* Quotients are taken by closed normal subgroups, so that they are again locally compact groups.
  A proper quotient of `G/N` is its quotient by a nontrivial closed normal subgroup, that is
  `G/M` for a closed normal subgroup `M` of `G` strictly containing `N` (closed subgroups of `G/N`
  correspond to closed subgroups of `G` containing `N`, and `(G/N)/(M/N) ≅ G/M` as topological
  groups). So the property of `G/N` is stated directly in terms of `G`.
* The source's remark that one may add assumptions (for example, `G` a connected real Lie group)
  offers a weaker fallback and is not stated.
* The statement records the affirmative answer, as the question is posed.
-/

namespace OMA.S_mo_211501

universe u

/-- A topological group is nilpotent-by-compact if it has a closed normal nilpotent subgroup with
compact quotient. -/
def IsNilpotentByCompact (H : Type u) [Group H] [TopologicalSpace H] : Prop :=
  ∃ N : Subgroup H, N.Normal ∧ IsClosed (N : Set H) ∧ Group.IsNilpotent N ∧ CompactSpace (H ⧸ N)

theorem main :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G],
      (∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) → ¬ IsNilpotentByCompact G →
        ∃ (N : Subgroup G) (_ : N.Normal), IsClosed (N : Set G) ∧ ¬ IsNilpotentByCompact (G ⧸ N) ∧
          ∀ (M : Subgroup G) (_ : M.Normal), IsClosed (M : Set G) → N < M →
            IsNilpotentByCompact (G ⧸ M) := by
  sorry

end OMA.S_mo_211501
