import Mathlib

/-!
# Just-not-nilpotent-by-compact quotient of a locally compact group

Source: https://mathoverflow.net/questions/211501
Credit: @bufoproover

A finitely generated group that is not virtually nilpotent admits a quotient
that is not virtually nilpotent, although all its proper quotients are.
The question asks for the analogous statement for locally compact groups:
if G is compactly generated and is not nilpotent-by-compact, must it have
a quotient G/N that is not nilpotent-by-compact but whose proper quotients
are all nilpotent-by-compact? The source also suggests allowing additional
hypotheses, such as G being a connected real Lie group. The statement below
is the affirmative assertion for the general question.

Locally compact groups are taken to be Hausdorff. Compact generation means
that a compact subset generates the whole group algebraically.
Nilpotent-by-compact means having a closed normal nilpotent subgroup with
compact quotient. All quotients carry the quotient topology and are taken
by closed normal subgroups. The initial kernel N may be trivial. A proper
quotient has nontrivial kernel, so the trivial quotient of a nontrivial
group counts as proper.
-/

namespace OMA.S_mo_211501

def NilpotentByCompact (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (N : Subgroup G) (hN : N.Normal),
    letI : N.Normal := hN
    IsClosed (N : Set G) ∧ Group.IsNilpotent (↥N) ∧ CompactSpace (G ⧸ N)

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G],
    (∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) →
    ¬ NilpotentByCompact G →
    ∃ (N : Subgroup G) (hN : N.Normal),
      letI : N.Normal := hN
      IsClosed (N : Set G) ∧
        ¬ NilpotentByCompact (G ⧸ N) ∧
        (∀ (M : Subgroup (G ⧸ N)) (hM : M.Normal),
          letI : M.Normal := hM
          IsClosed (M : Set (G ⧸ N)) → M ≠ ⊥ →
            NilpotentByCompact ((G ⧸ N) ⧸ M)) := by
  sorry

end OMA.S_mo_211501
