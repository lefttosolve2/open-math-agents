import Mathlib

/-!
Not every nondiscrete locally compact Hausdorff group has a uniquely divisible
identity neighborhood. A uniquely divisible open subgroup suffices, and a
uniquely divisible identity neighborhood cannot contain nonidentity torsion.
In a group of bounded exponent such a neighborhood exists exactly in the
discrete case. The compact group of sequences of residues modulo two gives a
counterexample.

Source: https://mathoverflow.net/questions/258686
-/

namespace OMA.S_mo_258686

def IsDivisibleNeighborhood {G : Type*} [AddGroup G] [TopologicalSpace G]
    (U : Set G) : Prop :=
  IsOpen U ∧ 0 ∈ U ∧ ∀ x ∈ U, ∀ n : ℕ, 0 < n → ∃! y, y ∈ U ∧ n • y = x

theorem main :
    (∀ (G : Type*) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      (U : Set G), IsDivisibleNeighborhood U →
        ∀ x ∈ U, ∀ n : ℕ, 0 < n → n • x = 0 → x = 0) ∧
    (∀ (G : Type*) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      (H : AddSubgroup G), IsOpen (H : Set G) →
        (∀ n : ℕ, 0 < n → Function.Bijective (fun x : H => n • x)) →
          IsDivisibleNeighborhood (H : Set G)) ∧
    (∀ (G : Type*) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] (n : ℕ),
      0 < n → (∀ x : G, n • x = 0) →
        ((∃ U : Set G, IsDivisibleNeighborhood U) ↔ DiscreteTopology G)) ∧
    (∃ (G : Type) (_ : AddGroup G) (_ : TopologicalSpace G)
      (_ : IsTopologicalAddGroup G) (_ : T2Space G) (_ : CompactSpace G),
      ¬ DiscreteTopology G ∧ ¬ ∃ U : Set G, IsDivisibleNeighborhood U) := by sorry

end OMA.S_mo_258686
