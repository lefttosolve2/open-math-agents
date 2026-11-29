import Mathlib

/-!
# Nilpotent groups all of whose normal subgroups are principal are exactly the cyclic groups

Source: https://mathoverflow.net/questions/116176
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question defines a group `G` to be principal if every normal subgroup of `G` is the normal
closure `⟨x^G⟩` of a single element `x`, and asks: "Is there at least a classification of
nilpotent (solvable) principal groups?" The answer notes that a principal nilpotent group is
cyclic. `main` formalises the classification of nilpotent principal groups, for every nilpotent
group (finite or infinite): such a group is principal if and only if it is cyclic.

Conventions: `Subgroup.normalClosure {x}` is the normal closure of `x`, and `Group.IsNilpotent G` is
Mathlib's nilpotency of a group.
-/

namespace OMA.S_mo_116176

theorem main : ∀ (G : Type) [Group G], Group.IsNilpotent G →
    ((∀ N : Subgroup G, N.Normal → ∃ x : G, N = Subgroup.normalClosure {x}) ↔ IsCyclic G) := by
  sorry

end OMA.S_mo_116176
