import Mathlib

/-!
# Which maximal closed subgroups are maximal subgroups?

Source: https://mathoverflow.net/questions/65360

For a maximal proper closed subgroup H of a Lie group, we give a criterion
in terms of finite products of compact sets and Haar measure. It holds more
generally in second countable locally compact Hausdorff groups.

Adjoin g and its inverse to a compact piece of H. Test whether some finite
power of the resulting set has positive Haar measure, or equivalently
whether some such power has interior. This detects precisely the elements
outside H which generate the whole group together with H. The exceptions
among elements outside H form a G-delta set.
-/

namespace OMA.S_mo_65360

open MeasureTheory Set TopologicalSpace
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G]

def MaximalClosed (H : Subgroup G) : Prop :=
  H ≠ ⊤ ∧ IsClosed (H : Set G) ∧
    ∀ K : Subgroup G, H < K → IsClosed (K : Set G) → K = ⊤

def Thick (H : Subgroup G) (g : G) : Prop :=
  ∃ C : Set G, IsCompact C ∧ C ⊆ H ∧ ∃ n : ℕ, (interior ((C ∪ {g,g⁻¹}) ^ n)).Nonempty

def Positive [MeasurableSpace G] (μ : Measure G) (H : Subgroup G) (g : G) : Prop :=
  ∃ C : Set G, IsCompact C ∧ C ⊆ H ∧ ∃ n : ℕ, 0 < μ ((C ∪ {g,g⁻¹}) ^ n)

def Exceptions (H : Subgroup G) : Set G :=
  {g | g ∉ H ∧ Subgroup.closure ((H : Set G) ∪ {g}) ≠ ⊤}

/-- A finite product test for ordinary maximality. The individual criterion
also describes all exceptional elements and yields their Borel complexity. -/
theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]
      [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      (H : Subgroup G), MaximalClosed H →
      (IsCoatom H ↔ ∀ g ∉ H, Positive μ H g) ∧
      (IsCoatom H ↔ ∀ g ∉ H, Thick H g) ∧
      (∀ g ∉ H, (Positive μ H g ↔ Thick H g) ∧
        (Thick H g ↔ Subgroup.closure ((H : Set G) ∪ {g}) = ⊤)) ∧
      IsGδ (Exceptions H) ∧
      ((H : Set G).Countable → IsCoatom H → (Set.univ : Set G).Countable) := by
  sorry

end OMA.S_mo_65360
