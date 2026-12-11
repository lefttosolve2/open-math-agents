import Mathlib

/-!
# Splitting subsets of cardinals

Source: https://mathoverflow.net/questions/168463/splitting-subsets-of-cardinals
Question by skew on MathOverflow. Lean formulation by @JohnnyHBomb.

We use the standard forcing convention that smaller conditions are stronger.
As in the question about adding an unbounded subset, κ is an infinite cardinal.
We index by the initial ordinal, including when κ is singular. The question
is stated in one fixed universe of sets (Type), with no bound on κ within it.

A name for a subset of κ can be given by a downward closed set U i of
conditions for each i. The interpreted subset consists of the indices i
for which the generic filter meets U i. Conversely, for a given name one
can take U i to consist of the conditions forcing membership of i.

For a ground-model unbounded X the two witnesses below every p say that
it is dense to force a member of X in the subset, and dense to force one
outside. A condition r forces the latter at j if no extension of r belongs
to U j. Applying the first clause to every final segment also forces the
subset itself to be unbounded.
-/

namespace OMA.S_mo_168463

open Cardinal

universe u

/-- Conditions with no common stronger condition. -/
def Incompatible {P : Type u} [PartialOrder P] (p q : P) : Prop :=
  ¬ ∃ r : P, r ≤ p ∧ r ≤ q

def Separative (P : Type u) [PartialOrder P] : Prop :=
  ∀ p q : P, ¬ p ≤ q → ∃ r ≤ p, Incompatible r q

def DenseBelow {P : Type u} [PartialOrder P] (p : P) (D : Set P) : Prop :=
  D ⊆ Set.Iic p ∧ ∀ q ≤ p, ∃ r ∈ D, r ≤ q

/-- Each cone has density exactly κ. No top condition is assumed. -/
def UniformDensity (P : Type u) [PartialOrder P] (κ : Cardinal.{u}) : Prop :=
  ∀ p : P, (∃ D : Set P, DenseBelow p D ∧ #D = κ) ∧
    ∀ D : Set P, DenseBelow p D → κ ≤ #D

/-- Some extension of p lies in U. -/
def CanMeet {P : Type u} [PartialOrder P] (U : Set P) (p : P) : Prop :=
  ∃ q ≤ p, q ∈ U

/-- Some extension of p has its entire cone disjoint from U. -/
def CanMiss {P : Type u} [PartialOrder P] (U : Set P) (p : P) : Prop :=
  ∃ r ≤ p, ∀ t ≤ r, t ∉ U

theorem main :
    ∀ (κ : Cardinal.{0}), ℵ₀ ≤ κ →
    ∀ (P : Type) [PartialOrder P], Nonempty P → Separative P → UniformDensity P κ →
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p : P,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  sorry

end OMA.S_mo_168463
