import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.PresentedGroup

/-!
# Are these two kernels isomorphic groups?

Source: https://mathoverflow.net/questions/366771
Credit: @shayan621993

The source gives a presentation of the group `B` and two quotient maps from
`B` onto the extraspecial groups `G(32, 49)` and `G(32, 50)`. It asks whether
the kernels of those two specific maps are isomorphic.
-/

namespace OMA.S_mo_366771

open scoped commutatorElement

inductive BGenerator
  | r11 | t11 | r12 | t12 | r21 | t21 | r22 | t22 | z

def bRelators : Set (FreeGroup BGenerator) :=
  let r11 := FreeGroup.of BGenerator.r11
  let t11 := FreeGroup.of BGenerator.t11
  let r12 := FreeGroup.of BGenerator.r12
  let t12 := FreeGroup.of BGenerator.t12
  let r21 := FreeGroup.of BGenerator.r21
  let t21 := FreeGroup.of BGenerator.t21
  let r22 := FreeGroup.of BGenerator.r22
  let t22 := FreeGroup.of BGenerator.t22
  let z := FreeGroup.of BGenerator.z
  {
    z ^ 2,
    (⁅r12⁻¹, t12⁻¹⁆ * t12⁻¹ * ⁅r11⁻¹, t11⁻¹⁆ * t11⁻¹ * (t11 * t12)) / z,
    (⁅r21⁻¹, t21⁆ * t21 * ⁅r22⁻¹, t22⁆ * t22 * (t22⁻¹ * t21⁻¹)) / z⁻¹,
    ⁅r11, r22⁆,
    ⁅r12, r22⁆,
    ⁅r11, r21⁆,
    ⁅r12, r21⁆ / (z⁻¹ * r21 * r22⁻¹ * z * r22 * r21⁻¹),
    ⁅r11, t22⁆,
    ⁅r12, t22⁆ / z⁻¹,
    ⁅r11, t21⁆ / z⁻¹,
    ⁅r12, t21⁆ / ⁅z⁻¹, t21⁆,
    ⁅r11, z⁆ / ⁅r21⁻¹, z⁆,
    ⁅r12, z⁆ / ⁅r22⁻¹, z⁆,
    ⁅t11, r22⁆,
    ⁅t12, r22⁆ / (t22⁻¹ * z * t22),
    ⁅t11, r21⁆ / (t21⁻¹ * z * t21),
    ⁅t12, r21⁆ / ⁅t22⁻¹, z⁆,
    ⁅t11, t22⁆,
    ⁅t12, t22⁆ / ⁅t22⁻¹, z⁆,
    ⁅t11, t21⁆ / ⁅t21⁻¹, z⁆,
    ⁅t12, t21⁆ / (t22⁻¹ * z * t22 * z⁻¹ * t21 * z * t22⁻¹ * z⁻¹ * t22 * t21⁻¹),
    ⁅t11, z⁆ / ⁅t21⁻¹, z⁆,
    ⁅t12, z⁆ / ⁅t22⁻¹, z⁆
  }

abbrev B := PresentedGroup bRelators

inductive QuotientGenerator
  | r1 | t1 | r2 | t2 | z

/-- `false` gives the presentation of G(32, 49), and `true` gives G(32, 50). -/
def quotientRelators (minusType : Bool) : Set (FreeGroup QuotientGenerator) :=
  let r1 := FreeGroup.of QuotientGenerator.r1
  let t1 := FreeGroup.of QuotientGenerator.t1
  let r2 := FreeGroup.of QuotientGenerator.r2
  let t2 := FreeGroup.of QuotientGenerator.t2
  let z := FreeGroup.of QuotientGenerator.z
  let squareOfSecondPair := if minusType then z else 1
  {
    r1 ^ 2, t1 ^ 2, r2 ^ 2 / squareOfSecondPair, t2 ^ 2 / squareOfSecondPair, z ^ 2,
    ⁅r1, z⁆, ⁅t1, z⁆, ⁅r2, z⁆, ⁅t2, z⁆,
    ⁅r1, r2⁆, ⁅t1, t2⁆,
    ⁅r1, t1⁆ / z⁻¹, ⁅r1, t2⁆, ⁅r2, t1⁆, ⁅r2, t2⁆ / z⁻¹
  }

abbrev Quotient (minusType : Bool) := PresentedGroup (quotientRelators minusType)

def generatorImage (minusType : Bool) : BGenerator → Quotient minusType
  | .r11 => PresentedGroup.of .t2
  | .t11 => PresentedGroup.of .t1
  | .r12 => PresentedGroup.of .t1 * PresentedGroup.of .r2
  | .t12 => PresentedGroup.of .r1
  | .r21 => PresentedGroup.of .t2 * PresentedGroup.of .r1
  | .t21 => PresentedGroup.of .r2
  | .r22 => PresentedGroup.of .t1
  | .t22 => PresentedGroup.of .t2
  | .z => PresentedGroup.of .z

/-- The quotient map in the source is specified by its generator images.
Its kernel in B is the image of the free-group lift's kernel under the
canonical projection to B. -/
def kernelInB (minusType : Bool) : Subgroup B :=
  (FreeGroup.lift (generatorImage minusType)).ker.map (PresentedGroup.mk bRelators)

theorem main : Nonempty (kernelInB false ≃* kernelInB true) := by
  sorry

end OMA.S_mo_366771
