import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Nilpotent

/-!
# A locally residually nilpotent variety of groups

Source: https://mathoverflow.net/questions/287867
Question by Giles Gardam. Formalization by @deepqntm.

A variety is specified by group laws. A word represents the identity under
every assignment of its variables in each group belonging to the variety.
-/

namespace OMA.S_mo_287867

universe u

def SatisfiesLaws (laws : Set (FreeGroup ℕ)) (G : Type u) [Group G] : Prop :=
  ∀ w ∈ laws, ∀ assignment : ℕ → G, FreeGroup.lift assignment w = 1

/-- Residual nilpotence is trivial intersection of the lower central series. -/
def IsResiduallyNilpotent (G : Type u) [Group G] : Prop :=
  (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥

theorem main :
    ∃ laws : Set (FreeGroup ℕ),
      (∀ (G : Type u) [Group G], Group.FG G → SatisfiesLaws laws G →
        IsResiduallyNilpotent G) ∧
      ∃ (G : Type u) (groupStructure : Group G),
        letI := groupStructure
        Group.FG G ∧ SatisfiesLaws laws G ∧ ¬ Group.IsNilpotent G := by
  sorry

end OMA.S_mo_287867
