import Mathlib

/-!
# Relation-free pairs are free bases

MathOverflow 368857 asks for the meaning of having no nonempty reduced relation.
The characterization in the comment is that the two elements freely generate
their subgroup, with the indicated elements as the basis.
https://mathoverflow.net/questions/368857/term-and-theories-about-relation-free-elements-in-a-group
-/

namespace OMA.S_mo_368857

universe u

theorem main : ∀ {G : Type u} [Group G] (a b : G),
    let generators : Bool → G := fun i => cond i b a
    (∀ w : List (Bool × Bool), FreeGroup.IsReduced w → w ≠ [] →
      FreeGroup.lift generators (FreeGroup.mk w) ≠ 1) ↔
    ∃ e : FreeGroup Bool ≃* Subgroup.closure (Set.range generators),
      ∀ i : Bool, (e (FreeGroup.of i) : G) = generators i := by
  sorry

end OMA.S_mo_368857
