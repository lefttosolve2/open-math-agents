import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Breuer-Guralnick-Kantor conjecture and infinite 3/2-generated groups

Source: https://mathoverflow.net/questions/324060
Credit: @gawydion

A group `G` is called 3/2-generated if every nontrivial element `g ∈ G \ {1}` lies in a
generating pair `{g, g'}` for `G`. The Breuer-Guralnick-Kantor conjecture characterizes finite
3/2-generated groups as those whose proper quotients are all cyclic. The question asks whether
this extends to arbitrary 2-generated groups: is every 2-generated group whose every proper
quotient is cyclic necessarily 3/2-generated?
-/

namespace OMA.S_mo_324060

theorem main :
    ∀ (G : Type) [Group G],
      (∃ a b : G, Subgroup.closure ({a, b} : Set G) = ⊤) →
      (∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → IsCyclic (G ⧸ N)) →
      ∀ g : G, g ≠ 1 →
        ∃ g' : G, Subgroup.closure ({g, g'} : Set G) = ⊤ := by
  sorry

end OMA.S_mo_324060
