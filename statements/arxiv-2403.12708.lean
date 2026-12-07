import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.ContinuousMap.Lattice

/-!
# Openness of the idempotent barycenter map for continuous t-norms

Source: https://arxiv.org/pdf/2403.12708v1, Corollary 4.5
Credit: @thatoneguy006

This states the universal openness claim in the abstract and Corollary 4.5
of version 1, using Definition 2.1 and the product topology from Section 2.
-/

namespace OMA.S_arxiv_2403_12708

open Set

abbrev Interval := Icc (0 : ℝ) 1

/-- A continuous triangular norm on the unit interval. -/
structure TNorm where
  mul : Interval → Interval → Interval
  continuous_mul : Continuous fun p : Interval × Interval => mul p.1 p.2
  comm : ∀ x y, mul x y = mul y x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mono : ∀ {x y u v}, x ≤ u → y ≤ v → mul x y ≤ mul u v
  one_mul : ∀ x, mul 1 x = x

/-- The test functions in Definition 2.1. -/
abbrev Test (X : Type) [TopologicalSpace X] := C(X, Interval)

/-- Pointwise scalar action on the test functions. -/
def scale {X : Type} [TopologicalSpace X] (s : TNorm) (c : Interval)
    (f : Test X) : Test X :=
  ⟨fun x => s.mul c (f x), s.continuous_mul.comp (continuous_const.prodMk f.continuous)⟩

/-- Idempotent measures, with the subspace topology inherited from the product
of unit intervals indexed by the continuous test functions. -/
def IsMeasure {X : Type} [TopologicalSpace X] (s : TNorm) (μ : Test X → Interval) : Prop :=
  μ (ContinuousMap.const X 1) = 1 ∧
    (∀ c f, μ (scale s c f) = s.mul c (μ f)) ∧
    (∀ f g, μ (f ⊔ g) = μ f ⊔ μ g)

abbrev Measures (s : TNorm) (X : Type) [TopologicalSpace X] :=
  {μ : Test X → Interval // IsMeasure s μ}

/-- The test function given by evaluation at one product coordinate. -/
def evalAt {X : Type} [TopologicalSpace X] {s : TNorm} (f : Test X) :
    Test (Measures s X) :=
  ⟨fun μ => μ.val f, (continuous_apply f).comp continuous_subtype_val⟩

/-- The barycenter on measures of measures, given by integration of each
coordinate projection. -/
def barycenter {X : Type} [TopologicalSpace X] (s : TNorm)
    (μ : Measures s (Measures s X)) : Measures s X := by
  refine ⟨fun f => μ.val (evalAt f), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · have h : evalAt (s := s) (ContinuousMap.const X 1) = ContinuousMap.const _ 1 :=
      ContinuousMap.ext fun ν => ν.property.1
    change μ.val (evalAt (ContinuousMap.const X 1)) = 1
    rw [h]
    exact μ.property.1
  · intro c f
    have h : evalAt (s := s) (scale s c f) = scale s c (evalAt f) :=
      ContinuousMap.ext fun ν => ν.property.2.1 c f
    change μ.val (evalAt (scale s c f)) = s.mul c (μ.val (evalAt f))
    rw [h]
    exact μ.property.2.1 c (evalAt f)
  · intro f g
    have h : evalAt (s := s) (f ⊔ g) = evalAt f ⊔ evalAt g :=
      ContinuousMap.ext fun ν => ν.property.2.2 f g
    change μ.val (evalAt (f ⊔ g)) = μ.val (evalAt f) ⊔ μ.val (evalAt g)
    rw [h]
    exact μ.property.2.2 (evalAt f) (evalAt g)

theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (s : TNorm), IsOpenMap (barycenter (X := X) s) := by
  sorry

end OMA.S_arxiv_2403_12708


