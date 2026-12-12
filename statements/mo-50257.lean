import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Homotopy.Basic

/-!
# MathOverflow 50257: Homotopy domination that splits a non-split epimorphism

Source: https://mathoverflow.net/questions/50257

Fix a non-split epimorphism `f : Gbar →* G`. Suppose that `Gbar` acts freely and continuously on a
topological space `X` and `G` acts freely and continuously on a topological space `Y`. If there
exist an `f`-equivariant continuous map `u : C(X, Y)` and a (not necessarily equivariant)
continuous map `d : C(Y, X)` such that `d.comp u` is homotopic to `ContinuousMap.id X`, must there
exist a topological space `Y'` with a free continuous action of `G`, an `f`-equivariant continuous
map `u' : C(X, Y')`, and a continuous map `d' : C(Y', X)` such that both `d'.comp u'` is homotopic
to `ContinuousMap.id X` and `u'.comp d'` is homotopic to `ContinuousMap.id Y'`?
-/

namespace OMA.S_mo_50257

universe u

/-- A group homomorphism `f : Gbar →* G` is a non-split epimorphism if it is surjective and admits
no right-inverse group homomorphism `s : G →* Gbar`. -/
def IsNonSplitEpimorphism {Gbar G : Type u} [Group Gbar] [Group G] (f : Gbar →* G) : Prop :=
  Function.Surjective f ∧ ¬ ∃ s : G →* Gbar, f.comp s = MonoidHom.id G

/-- A group action of `G` on `X` is free if every element fixing some point is trivial. -/
def IsFreeAction (G : Type u) [Group G] (X : Type u) [MulAction G X] : Prop :=
  ∀ (g : G) (x : X), g • x = x → g = 1

/-- Existence of a topological space `Y'` with a free continuous action of `G`, an `f`-equivariant
continuous map `u' : C(X, Y')`, and a continuous map `d' : C(Y', X)` such that `d'.comp u'` is
homotopic to `ContinuousMap.id X` and `u'.comp d'` is homotopic to `ContinuousMap.id Y'`. -/
inductive AdmitsEquivariantHomotopyEquiv {Gbar G : Type u} [Group Gbar] [Group G]
    (f : Gbar →* G) (X : Type u) [TopologicalSpace X] [MulAction Gbar X] : Prop where
  | intro (Y' : Type u) [TopologicalSpace Y'] [MulAction G Y'] [ContinuousConstSMul G Y']
      (free : IsFreeAction G Y')
      (u' : C(X, Y')) (d' : C(Y', X))
      (equivariant : ∀ (g : Gbar) (x : X), u' (g • x) = f g • u' x)
      (left_homotopic : (d'.comp u').Homotopic (ContinuousMap.id X))
      (right_homotopic : (u'.comp d').Homotopic (ContinuousMap.id Y')) :
      AdmitsEquivariantHomotopyEquiv f X

/-- Can every homotopy domination `(u, d)` between free `Gbar`- and `G`-spaces along a non-split
group epimorphism `f : Gbar →* G` (with `u` `f`-equivariant and `d` arbitrary) be promoted to a
homotopy equivalence `(u', d')` with a free `G`-space `Y'`? -/
theorem main :
    ∀ (Gbar G : Type u) [Group Gbar] [Group G] (f : Gbar →* G),
      IsNonSplitEpimorphism f →
      ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
        [MulAction Gbar X] [ContinuousConstSMul Gbar X]
        [MulAction G Y] [ContinuousConstSMul G Y],
        IsFreeAction Gbar X →
        IsFreeAction G Y →
        ∀ (u : C(X, Y)) (d : C(Y, X)),
          (∀ (g : Gbar) (x : X), u (g • x) = f g • u x) →
          (d.comp u).Homotopic (ContinuousMap.id X) →
          AdmitsEquivariantHomotopyEquiv f X := by
  sorry

end OMA.S_mo_50257
