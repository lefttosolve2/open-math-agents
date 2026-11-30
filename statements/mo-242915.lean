import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Individual fibrations and homotopy equalizers

https://mathoverflow.net/questions/242915

The answer addresses the proposed criterion that both maps are fibrations.
We formulate it for topological spaces with the path-space homotopy equalizer
and Hurewicz fibrations. A counterexample with Hurewicz fibrations also refutes
the criterion with Serre fibrations.
-/

open scoped unitInterval Topology Topology.Homotopy

namespace OMA.S_mo_242915

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopy lifting for every parameter space. -/
def IsHurewiczFibration (p : C(X, Y)) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (u : C(Z, X)) (H : C(I × Z, Y)),
    (∀ z, H (0, z) = p (u z)) →
    ∃ L : C(I × Z, X), (∀ z, L (0, z) = u z) ∧ ∀ w, p (L w) = H w

/-- The path-space model, with the topology from the product and the compact-open mapping space. -/
def PathEqualizer (f g : C(X, Y)) :=
  {q : X × C(I, Y) // q.2 0 = f q.1 ∧ q.2 1 = g q.1}

instance (f g : C(X, Y)) : TopologicalSpace (PathEqualizer f g) :=
  inferInstanceAs (TopologicalSpace {q : X × C(I, Y) // q.2 0 = f q.1 ∧ q.2 1 = g q.1})

/-- The comparison sends each point of the strict equalizer to the constant path. -/
def comparison (f g : C(X, Y)) : C({x : X // f x = g x}, PathEqualizer f g) where
  toFun x := ⟨(x.1, ContinuousMap.const I (f x.1)), rfl, x.2⟩
  continuous_toFun := by
    change Continuous (fun x : {x : X // f x = g x} =>
      (⟨(x.1, ContinuousMap.const I (f x.1)), rfl, x.2⟩ : PathEqualizer f g))
    exact (continuous_subtype_val.prodMk
      (ContinuousMap.continuous_const'.comp (f.continuous.comp continuous_subtype_val))).subtype_mk _

def mapComponents (p : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (p x))
    (by
      intro x y γ
      exact ZerothHomotopy.sound (γ.map p.continuous))

def mapHomotopyGroup (p : C(X, Y)) (n : ℕ) (x : X) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (p x) :=
  Quotient.map
    (fun q : Ω^ (Fin n) X x => ⟨p.comp q.1, fun t ht => congrArg p (q.2 t ht)⟩)
    (by
      rintro q r ⟨H⟩
      exact ⟨H.compContinuousMap p⟩)

def IsWeakHomotopyEquivalence (p : C(X, Y)) : Prop :=
  Function.Bijective (mapComponents p) ∧
    ∀ (n : ℕ) (x : X), Function.Bijective (mapHomotopyGroup p (n + 1) x)

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y)),
      IsHurewiczFibration f → IsHurewiczFibration g →
      IsWeakHomotopyEquivalence (comparison f g) := by
  sorry

end OMA.S_mo_242915
