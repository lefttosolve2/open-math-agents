import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Geometry.Manifold.Instances.Real

open Set Topology
open scoped ContDiff Manifold

namespace OMA.S_mo_430382

def cylinderRel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : (X × unitInterval) ⊕ Y → (X × unitInterval) ⊕ Y → Prop
  | Sum.inl (x, t), Sum.inr y => t = 1 ∧ f x = y
  | _, _ => False

def Cylinder {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) := Quot (cylinderRel f)

instance {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : TopologicalSpace (Cylinder f) :=
  inferInstanceAs (TopologicalSpace (Quot (cylinderRel f)))

def base {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : Cylinder f :=
  Quot.mk (cylinderRel f) (Sum.inl (x, 0))

def top {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (y : Y) : Cylinder f :=
  Quot.mk (cylinderRel f) (Sum.inr y)

abbrev Euclidean (d : ℕ) := Fin d → ℝ
abbrev Sphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

noncomputable def inSphere (d : ℕ) (p : Euclidean d) : Sphere d :=
  (onePointEquivSphereOfFinrankEq (V := Euclidean d) (ι := Fin (d + 1)) (by simp)) (p : OnePoint (Euclidean d))

def ExtensionProperty (d : ℕ) : Prop := ∀ (E F X Y : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold (𝓘(ℝ, E)) ∞ X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace F Y] [IsManifold (𝓘(ℝ, F)) ∞ Y]
    (f : ContinuousMap.HomotopyEquiv X Y)
    (e : Cylinder f.toFun → Euclidean d), IsEmbedding e →
    let i₁ := inSphere d ∘ e ∘ base f.toFun
    let i₂ := inSphere d ∘ e ∘ top f.toFun
    ∃ h : ContinuousMap.HomotopyEquiv (Sphere d) (Sphere d),
      (∀ x, h (i₁ x) = i₂ (f x)) ∧
      ∃ k : ContinuousMap.HomotopyEquiv {z : Sphere d // z ∉ range i₁} {z : Sphere d // z ∉ range i₂},
        ∀ x, (k x).val = h x.val

/--
MathOverflow 430382, https://mathoverflow.net/questions/430382

Suppose a homotopy equivalence between manifolds has its mapping cylinder embedded
in Euclidean d-space. Does a self homotopy equivalence of the d-sphere extend
the given map between the two embedded ends and restrict to a homotopy equivalence
between their complements?

> I am also willing to assume d is arbitrarily high.
-/
theorem main : ∀ d, ExtensionProperty d := by
  sorry

end OMA.S_mo_430382