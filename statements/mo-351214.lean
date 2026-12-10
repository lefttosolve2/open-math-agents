import Mathlib

/-!
# Composition of couplings as a pullback construction

The question asks whether the composition of two couplings is a categorical
pullback for nonexpansive maps which do not increase the pushed-forward
measure. For probability measures this measure inequality implies equality.

We use the supremum product metric. A joining is a joint law on X,Y,Z
with the prescribed adjacent pair laws. The usual pointwise pullback
with a given probability joining has the ordinary universal property
exactly when every probability joining with these marginals is the same.
For two endpoint-valued fair coins over a singleton middle, the diagonal
and opposite joinings have the same pair laws. The obstruction rules out
a pullback on any candidate carrier with measurable projections.

For standard Borel middle and final spaces, gluing with the conditional
kernel gives the adjacent marginals and the correct composed endpoint
law. A cone lifts uniquely through this joining precisely when its joint
law satisfies conditional independence given the middle coordinate.
If the first coordinate is a measurable function of the middle one,
the joining actually has the ordinary universal property.

Original question by MathOverflow user george
https://mathoverflow.net/questions/351214/
Alex Simpson, Category-Theoretic Structure for Independence and
Conditional Independence, Example 6.2
https://alexksimpson.github.io/Papers/conditional-independence.pdf
-/

open ProbabilityTheory MeasureTheory Set
open scoped ProbabilityTheory ENNReal
noncomputable section
namespace OMA.S_mo_351214
universe u

section
variable {X Y Z W : Type u}

def first (s : (X × Y) × Z) := s.1

def second (s : (X × Y) × Z) := (s.1.2,s.2)

def outer (s : (X × Y) × Z) := (s.1.1,s.2)

def arrow {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    (f : X → Y) (μ : Measure X) (ν : Measure Y) := LipschitzWith 1 f ∧ MeasurePreserving f μ ν

def joins [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (L : Measure (X × Y)) (R : Measure (Y × Z)) (m : Measure ((X × Y) × Z)) :=
  m.map first = L ∧ m.map second = R

def universal [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    [PseudoMetricSpace Z] [MeasurableSpace Z]
    (L : Measure (X × Y)) (R : Measure (Y × Z)) (m : Measure ((X × Y) × Z)) : Prop :=
  ∀ (V : Type u) [PseudoMetricSpace V] [MeasurableSpace V] (ρ : Measure V) [IsProbabilityMeasure ρ],
    ∀ (f : V → X × Y) (g : V → Y × Z), arrow f ρ L → arrow g ρ R →
      (∀ v, (f v).2 = (g v).1) → ∃! k : V → (X × Y) × Z,
        arrow k ρ m ∧ (∀ v, first (k v) = f v) ∧ (∀ v, second (k v) = g v)
end

section
variable {X Y Z : Type u} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace Y] [PseudoMetricSpace Z] [MeasurableSpace Z]

def graphLift (a : Y → X) (yz : Y × Z) := ((a yz.1,yz.1),yz.2)
end

section
variable {X Y Z : Type u} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace Y] [PseudoMetricSpace Z] [MeasurableSpace Z]

def coin {A : Type*} [MeasurableSpace A] (x y : A) : Measure A :=
  (2:ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac y)

abbrev UnitInterval := Set.Icc (0:ℝ) 1

def diagonal : Measure ((UnitInterval × Unit) × UnitInterval) := coin ((0,()),0) ((1,()),1)

def opposite : Measure ((UnitInterval × Unit) × UnitInterval) := coin ((0,()),1) ((1,()),0)

def leftCoin : Measure (UnitInterval × Unit) := coin (0,()) (1,())

def rightCoin : Measure (Unit × UnitInterval) := coin ((),0) ((),1)
end

section
def admitsPair {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V] (ν : Measure V)
    (l : V → UnitInterval × Unit) (r : V → Unit × UnitInterval) (m : Measure ((UnitInterval × Unit) × UnitInterval)) : Prop :=
  ∃ k : (UnitInterval × Unit) × UnitInterval → V, arrow k m ν ∧ (∀ w, l (k w) = first w) ∧ (∀ w, r (k w) = second w)
end

section
variable {X Y Z V : Type u} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace V]

def independentCone (L : Measure (X × Y)) (Q : Kernel Y Z) (ρ : Measure V)
    (f : V → X × Y) (g : V → Y × Z) : Prop :=
  ∀ A : Set (X × Y), MeasurableSet A → ∀ B : Set Z, MeasurableSet B →
    ρ ((f ⁻¹' A) ∩ ((fun v => (g v).2) ⁻¹' B)) = ∫⁻ xy in A, Q xy.2 B ∂L
end

section
theorem main :
    (∀ (X Y : Type u) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : X → Y), Measurable f →
      (μ.map f ≤ ν ↔ MeasurePreserving f μ ν)) ∧
    (∀ (X Y Z : Type u) [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
      [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
      (L : Measure (X × Y)) (R : Measure (Y × Z)) (m : Measure ((X × Y) × Z)),
      universal L R m ↔ ∀ other : Measure ((X × Y) × Z), IsProbabilityMeasure other → joins L R other → other=m) ∧
    (∀ (X Y Z : Type u) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
      [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
      (L : Measure (X × Y)) (R : Measure (Y × Z)) [IsProbabilityMeasure L] [IsProbabilityMeasure R],
      L.snd = R.fst → let m := L ⊗ₘ R.condKernel.prodMkLeft X
        IsProbabilityMeasure m ∧ joins L R m ∧
        m.map outer = L.fst ⊗ₘ (R.condKernel ∘ₖ L.condKernel)) ∧
    (∀ (X Y Z V : Type u) [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] [PseudoMetricSpace V]
      [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace V]
      (L : Measure (X × Y)) [IsProbabilityMeasure L] (Q : Kernel Y Z) [IsMarkovKernel Q] (ρ : Measure V)
      [IsProbabilityMeasure ρ] (f : V → X × Y) (g : V → Y × Z), arrow f ρ L → arrow g ρ (L.snd ⊗ₘ Q) →
      (∀ v, (f v).2 = (g v).1) →
      (independentCone L Q ρ f g ↔ ∃! k : V → (X × Y) × Z, arrow k ρ (L ⊗ₘ Q.prodMkLeft X) ∧
        (∀ v, first (k v) = f v) ∧ (∀ v, second (k v) = g v))) ∧
    (∀ (X Y Z : Type u) [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
      [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableEq X]
      (R : Measure (Y × Z)) [IsProbabilityMeasure R] (a : Y → X), Measurable a →
      let L := R.fst.map (fun y => (a y,y))
      let m := R.map (graphLift a)
      joins L R m ∧ universal L R m) ∧
    (IsProbabilityMeasure diagonal ∧ IsProbabilityMeasure opposite ∧ diagonal ≠ opposite ∧
      (arrow first diagonal leftCoin ∧ arrow second diagonal rightCoin) ∧
      (arrow first opposite leftCoin ∧ arrow second opposite rightCoin) ∧
      ∀ (V : Type u) [PseudoMetricSpace V] [MeasurableSpace V] (ν : Measure V)
      (l : V → UnitInterval × Unit) (r : V → Unit × UnitInterval), Measurable l → Measurable r →
        ¬ (admitsPair ν l r diagonal ∧ admitsPair ν l r opposite)) := by
  sorry
end

end OMA.S_mo_351214
