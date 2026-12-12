import Mathlib

namespace OMA.S_mo_368240

open scoped Ordinal

abbrev W : Type := (ω₁ : Ordinal.{0}).ToType

-- Add(ω₁) with countable conditions. Stronger conditions extend the graph.
def Cond := {s : Set (W × Bool) // s.Countable ∧
  ∀ a i j, (a, i) ∈ s → (a, j) ∈ s → i = j}

def Extends (q p : Cond) : Prop := p.val ⊆ q.val

-- Countable closure preserves ω₁, so the same W indexes all subsets in V[G].
-- A subset name lists conditions witnessing membership for each ordinal.
abbrev SubsetName := W → Set Cond

def ForcesMem (p : Cond) (a : W) (A : SubsetName) : Prop :=
  ∀ q, Extends q p → ∃ r, Extends r q ∧ ∃ s ∈ A a, Extends r s

def ForcesCofinalBelow (p : Cond) (C : SubsetName) (d : W) : Prop :=
  ∀ a < d, ∀ q, Extends q p →
    ∃ r, Extends r q ∧ ∃ b, a < b ∧ b < d ∧ ForcesMem r b C

def ForcesClub (p : Cond) (C : SubsetName) : Prop :=
  (∀ a : W, ∀ q, Extends q p →
    ∃ r, Extends r q ∧ ∃ b, a < b ∧ ForcesMem r b C) ∧
  (∀ q, Extends q p → ∀ d : W, (∃ a, a < d) →
    ForcesCofinalBelow q C d → ForcesMem q d C)

-- p forces inclusion modulo NS after restricting both names to the generic color i.
def ForcesLE (p : Cond) (i : Bool) (A B : SubsetName) : Prop :=
  ∃ C, ForcesClub p C ∧ ∀ q, Extends q p → ∀ a : W,
    (a, i) ∈ q.val → ForcesMem q a C → ForcesMem q a A → ForcesMem q a B

-- An order isomorphism of Boolean algebras is a Boolean algebra isomorphism.
-- Testing every condition makes F respect equality of classes locally, so it
-- induces an order embedding in V[G]. The second clause gives surjectivity.
-- Conversely, the forcing maximum principle lets us choose names for the
-- isomorphism, each image representative, and each preimage representative.
theorem main :
    ∃ F : SubsetName → SubsetName,
      (∀ p A B, ForcesLE p false A B ↔ ForcesLE p true (F A) (F B)) ∧
      (∀ B, ∃ A, ∀ p, ForcesLE p true (F A) B ∧ ForcesLE p true B (F A)) := by sorry

end OMA.S_mo_368240
