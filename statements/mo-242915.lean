import Mathlib

/-! # Criterion for a equalizer to be a homotopy equalizer in spaces
https://mathoverflow.net/questions/242915 -/
namespace OMA.S_mo_242915
open scoped unitInterval
abbrev H {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X,Y)) :=
  {q : X × C(I,Y) // q.2 0 = f q.1 ∧ q.2 1 = g q.1}
abbrev E {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X,Y)) := {x : X // f x = g x}
noncomputable def inc {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X,Y)) : C(E f g,H f g) :=
  ⟨fun x => ⟨(x.1, ContinuousMap.const I (f x.1)), rfl, x.2⟩, (continuous_subtype_val.prodMk (ContinuousMap.continuous_const'.comp (f.continuous.comp continuous_subtype_val))).subtype_mk _⟩
/-- It suffices to lift the comparison path in the first coordinate while holding the second fixed; no lifts of arbitrary paths in the product are required. -/
theorem main : ∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X,Y)),
    ∀ L : C(I × H f g,X), (∀ q, L (0,q) = q.1.1) →
    (∀ t q, f (L (t,q)) = q.1.2 t) → (∀ t q, g (L (t,q)) = g q.1.1) →
    ∃ r : C(H f g,E f g), ((inc f g).comp r).Homotopic (ContinuousMap.id _) ∧
      (r.comp (inc f g)).Homotopic (ContinuousMap.id _) := by sorry
end OMA.S_mo_242915
