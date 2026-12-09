import Mathlib

/-!
# Generalization of formal schemes

Source: https://mathoverflow.net/questions/492011

The post asks two questions:
1. Is there a generalization of formal schemes in condensed mathematics? (open-ended)
2. Are admissible topological rings compactly generated?

We formalize the sharp second question using the standard definition of an admissible topological
ring from formal scheme theory (EGA 0_I, §7.1.2; Stacks Project, Tag 07E8): a commutative
topological ring `A` is linearly topologized (`IsLinearTopology A A`, i.e. `0` has a fundamental
system of neighborhoods consisting of ideals) and admits an ideal of definition, namely an open
ideal `I : Ideal A` such that every neighborhood of `0` contains `I ^ n` for some `n ≥ 1`.
Following the affine formal scheme setting (EGA I, §10.1; Stacks Project, Tag 0AHZ), we include
separatedness (`T2Space A`) and completeness (`CompleteSpace A` with respect to the canonical
additive uniformity `IsTopologicalAddGroup.rightUniformSpace A`), and test compact generation
via Mathlib's `CompactlyGeneratedSpace A` (coinduced by continuous maps from compact Hausdorff
spaces, matching condensed mathematics).
-/

namespace OMA.S_mo_492011

/-- An ideal `I` of a commutative topological ring `A` is an ideal of definition (Stacks Project,
Tag 07E8; EGA 0_I, §7.1.2) if `I` is open and every neighborhood of `0` contains `I ^ n` for some
`n ≥ 1`. -/
def IsIdealOfDefinition {A : Type*} [CommRing A] [TopologicalSpace A] (I : Ideal A) : Prop :=
  IsOpen (I : Set A) ∧
    ∀ U ∈ nhds (0 : A), ∃ n : ℕ, 1 ≤ n ∧ ((I ^ n : Ideal A) : Set A) ⊆ U

/-- A commutative topological ring `A` is admissible (Stacks Project, Tag 07E8; EGA 0_I, §7.1.2) if
it is linearly topologized and has an ideal of definition. -/
def IsAdmissibleRing (A : Type*) [CommRing A] [TopologicalSpace A] : Prop :=
  IsLinearTopology A A ∧ ∃ I : Ideal A, IsIdealOfDefinition I

/-- Are (separated, complete) admissible topological rings compactly generated? -/
theorem main :
    ∀ (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A],
      IsAdmissibleRing A →
      @CompleteSpace A (IsTopologicalAddGroup.rightUniformSpace A) →
      CompactlyGeneratedSpace A := by
  sorry

end OMA.S_mo_492011
