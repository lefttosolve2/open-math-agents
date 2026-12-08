import Mathlib.GroupTheory.Finiteness

/-!
# A relation on the set of isomorphism classes of finitely generated groups

Source: https://mathoverflow.net/questions/204434

Let `𝒢` denote the collection of isomorphism classes of finitely generated groups. Two
classes `[B], [C] ∈ 𝒢` satisfy the non-discernability relation `[B] ND [C]` when there
exists a finitely generated group `A` such that `A × B` is isomorphic to `A × C`. This
defines an equivalence relation on `𝒢`.

Question (a) asks whether one can find a finitely generated group `B` whose `ND`-class has
only one element, meaning that every finitely generated group `C` with `[B] ND [C]` is
isomorphic to `B`.
-/

namespace OMA.S_mo_204434

universe u

/-- Two groups `B` and `C` are non-discernable if there exists a finitely generated group `A`
such that `A × B` is isomorphic to `A × C`. -/
def NonDiscernable (B C : Type u) [Group B] [Group C] : Prop :=
  ∃ (A : Type u) (_ : Group A), Group.FG A ∧ Nonempty ((A × B) ≃* (A × C))

/-- A group `B` has singleton non-discernability class among finitely generated groups if every
finitely generated group `C` satisfying `NonDiscernable B C` is isomorphic to `B`. -/
def HasSingletonNDClass (B : Type u) [Group B] : Prop :=
  ∀ (C : Type u) [Group C], Group.FG C → NonDiscernable B C → Nonempty (B ≃* C)

/-- Question (a): does there exist a finitely generated group whose non-discernability class
consists of a single isomorphism class? -/
theorem main :
    ∃ (B : Type u) (_ : Group B), Group.FG B ∧ HasSingletonNDClass B := by
  sorry

end OMA.S_mo_204434
