import Mathlib

open scoped unitInterval Topology Topology.Homotopy

namespace OMA.S_mo_212920

def DoldFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (g : C(Z, E)) (H : C(I × Z, B)),
    (∀ z, H (0, z) = p (g z)) →
    ∃ (Htilde K : C(I × Z, E)),
      (∀ t z, p (Htilde (t, z)) = H (t, z)) ∧
      (∀ z, K (0, z) = g z) ∧
      (∀ z, K (1, z) = Htilde (0, z)) ∧
      (∀ s z, p (K (s, z)) = p (g z))

def StrictPullback {B B' A' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace A'] (p : C(B, B')) (f : C(A', B')) : Type :=
  {x : B × A' // p x.1 = f x.2}

instance {B B' A' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace A'] (p : C(B, B')) (f : C(A', B')) :
    TopologicalSpace (StrictPullback p f) :=
  inferInstanceAs (TopologicalSpace {x : B × A' // p x.1 = f x.2})

def MappingPullback {B B' A' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace A'] (p : C(B, B')) (f : C(A', B')) : Type :=
  {x : B × C(I, B') × A' // p x.1 = x.2.1 0 ∧ x.2.1 1 = f x.2.2}

instance {B B' A' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace A'] (p : C(B, B')) (f : C(A', B')) :
    TopologicalSpace (MappingPullback p f) :=
  inferInstanceAs (TopologicalSpace {x : B × C(I, B') × A' // p x.1 = x.2.1 0 ∧ x.2.1 1 = f x.2.2})

def canonicalMap {B B' A' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace A'] (p : C(B, B')) (f : C(A', B')) :
    C(StrictPullback p f, MappingPullback p f) where
  toFun x := ⟨(x.1.1, ContinuousMap.const I (p x.1.1), x.1.2), rfl, x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
    exact (ContinuousMap.const'.2.comp (p.continuous.comp (continuous_fst.comp continuous_subtype_val)))

def zerothHomotopyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (φ x)) fun _ _ h =>
    ZerothHomotopy.sound (h.map φ.continuous)

def homotopyGroupMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) (n : ℕ) (x : X) : π_ (n + 1) X x → π_ (n + 1) Y (φ x) :=
  Quotient.lift
    (fun α : Ω^ (Fin (n + 1)) X x =>
      Quotient.mk (GenLoop.Homotopic.setoid (Fin (n + 1)) (φ x))
        ⟨φ.comp α.1, fun y hy => by simp [α.2 y hy]⟩)
    (fun a b ⟨H⟩ => Quotient.sound ⟨{
      toFun := fun p => φ (H p)
      continuous_toFun := φ.continuous.comp H.continuous
      map_zero_left := fun y => by simp [H.apply_zero]
      map_one_left := fun y => by simp [H.apply_one]
      prop' := fun t y hy => congrArg φ (H.eq_fst t hy) }⟩)

def IsWeakHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) : Prop :=
  Function.Bijective (zerothHomotopyMap φ) ∧
    ∀ (n : ℕ) (x : X), Function.Bijective (homotopyGroupMap φ n x)

theorem main :
    ∀ (B B' A' : Type) [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace A']
      (p : C(B, B')) (f : C(A', B')),
      DoldFibration p →
      ∃ he : ContinuousMap.HomotopyEquiv (StrictPullback p f) (MappingPullback p f),
        he.toFun = canonicalMap p f ∧
        IsWeakHomotopyEquiv he.toFun ∧
        IsWeakHomotopyEquiv he.invFun := by
  sorry

end OMA.S_mo_212920
