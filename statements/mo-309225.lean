import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Sheaves on an increasing closed exhaustion

Source: https://mathoverflow.net/questions/309225

A sheaf of sets is represented by its étale space, a local homeomorphism to
the base. Its inverse image on a subspace is represented by the restricted
projection. The base carries the final topology, as specified by the author
in the comments.

Compatible stage restrictions determine a global sheaf up to a unique
isomorphism extending the given stage isomorphisms, if it exists. The
existence assertion fails even for a system whose restriction to every
earlier base is that earlier sheaf itself. For such a system the restricted
tail diagrams are constant up to canonical isomorphism, and the given
stage sheaves are their colimits. In the example even the universal
global cocone fails to exist. The final topology on the total space makes
continuous maps from it over the base exactly the compatible stage cocones.

The example has two side points per index, with both sides converging to
an origin. Each side specializes from a common tip on the base and from a
separate tip upstairs. Stage `n` contains all sides and the first `n` tips.
At any finite stage an origin chart can omit all of its tips. A global
origin chart would have to contain both tips at every sufficiently large
index. In the universal-property argument, a cocone can retain a specified
pair of tips by identifying the two tips at all other indices.
-/

open Set Topology

namespace OMA.S_mo_309225

def FinalExhaustion {X : Type*} [TopologicalSpace X] (A : ℕ → Set X) : Prop :=
  (∀ n, IsClosed (A n)) ∧ Monotone A ∧ (∀ x, ∃ n, x ∈ A n) ∧
    ∀ U : Set X, (∀ n, IsOpen ((Subtype.val : A n → X) ⁻¹' U)) → IsOpen U

def restrictProjection {X E : Type*} (p : E → X) (A : Set X) :
    (p ⁻¹' A) → A :=
  fun z => ⟨p z.val, z.property⟩

def Over {X E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (p : E → X) (q : F → X) (A : Set X) (e : (p ⁻¹' A) ≃ₜ (q ⁻¹' A)) : Prop :=
  ∀ z, q (e z).val = p z.val

def Compatible {X E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (p : E → X) (q : F → X) (A : ℕ → Set X)
    (e : ∀ n, (p ⁻¹' A n) ≃ₜ (q ⁻¹' A n)) : Prop :=
  ∀ i j (z : p ⁻¹' A i) (w : p ⁻¹' A j),
    z.val = w.val → (e i z).val = (e j w).val

def MapOver {X E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (p : E → X) (q : F → X) (f : E → F) : Prop :=
  Continuous f ∧ ∀ z, q (f z) = p z

def UniversalCocone {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F]
    (p : E → X) (q : F → X) (f : E → F) : Prop :=
  MapOver p q f ∧
    ∀ (G : Type) [TopologicalSpace G] (r : G → X), IsLocalHomeomorph r →
      ∀ g : E → G, MapOver p r g →
        ∃! h : F → G, MapOver q r h ∧ ∀ z, h (f z) = g z

theorem main :
    (∀ {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F],
      ∀ (A : ℕ → Set X), FinalExhaustion A →
      ∀ (p : E → X) (q : F → X), IsLocalHomeomorph p → IsLocalHomeomorph q →
      ∀ (e : ∀ n, (p ⁻¹' A n) ≃ₜ (q ⁻¹' A n)),
        (∀ n, Over p q (A n) (e n)) → Compatible p q A e →
        ∃! h : E ≃ₜ F, ∀ n (z : p ⁻¹' A n), h z.val = (e n z).val) ∧
    (∃ (X E : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace E)
        (A : ℕ → Set X) (p : E → X),
      FinalExhaustion A ∧ FinalExhaustion (fun n => p ⁻¹' A n) ∧ Continuous p ∧
      (∀ n, IsLocalHomeomorph (restrictProjection p (A n))) ∧
      (¬ ∃ (F : Type*) (_ : TopologicalSpace F) (q : F → X),
        IsLocalHomeomorph q ∧
        ∀ n, ∃ e : (p ⁻¹' A n) ≃ₜ (q ⁻¹' A n), Over p q (A n) e) ∧
      (¬ ∃ (F : Type*) (_ : TopologicalSpace F) (q : F → X) (f : E → F),
        IsLocalHomeomorph q ∧ UniversalCocone p q f)) := by
  sorry

end OMA.S_mo_309225
