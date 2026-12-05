import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Hausdorff

/-!
# Intermediate Borel complexity of equality of coded open sets

Source: https://mathoverflow.net/questions/376962
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

An enumeration of a subbase codes an open set by the union of the
subbasic opens selected by a binary sequence. The question asks whether
a second-countable Hausdorff space can make equality of these unions
properly Π⁰_α for some countable ordinal α > 2. The code pairs carry the
product of the Cantor-space topologies.
-/

namespace OMA.S_mo_376962

/-- The Π⁰_α classes start with closed sets, then take countable intersections
of complements of sets from strictly lower classes. -/
def IsPiClass {X : Type} [TopologicalSpace X] (a : Ordinal) (A : Set X) : Prop :=
  if a ≤ 1 then IsClosed A else
    ∃ B : ℕ → Set X, A = ⋂ n, B n ∧
      ∀ n : ℕ, ∃ b : Set.Iio a, 1 ≤ b.val ∧ IsPiClass b.val (B n)ᶜ
termination_by a
decreasing_by exact b.property

/-- The set of pairs of binary codes which select the same union. -/
def equalUnions {X : Type} (B : ℕ → Set X) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {p | (⋃ n : {n : ℕ // p.1 n = true}, B n) =
    (⋃ n : {n : ℕ // p.2 n = true}, B n)}

theorem main :
    ∃ (X : Type) (B : ℕ → Set X) (a : Ordinal),
      @T2Space X (TopologicalSpace.generateFrom (Set.range B)) ∧
      Countable (Set.Iio a) ∧ 2 < a ∧
      IsPiClass a (equalUnions B) ∧ ¬ IsPiClass a (equalUnions B)ᶜ := by
  sorry

end OMA.S_mo_376962
