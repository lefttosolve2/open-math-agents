import OMAStatements.S_mo_320756
import Mathlib

namespace OMA.W268K

open CategoryTheory CategoryTheory.Limits

abbrev M : Type → Type := Except Bool

section Eq

variable {X Y : KleisliCat M} (f g : X ⟶ Y)

def EqObj : KleisliCat M := {x : (X : Type) // f x = g x}

def eqι : EqObj f g ⟶ X := fun e => (pure e.1 : M X)

lemma eqι_cond : eqι f g ≫ f = eqι f g ≫ g := by
  funext e
  exact e.2

def eqFork : Fork f g := Fork.ofι (eqι f g) (eqι_cond f g)

def eqLift {W : KleisliCat M} (k : W ⟶ X) (h : k ≫ f = k ≫ g) : W ⟶ EqObj f g :=
  fun w => match hk : (k w : M X) with
    | .ok x => .ok ⟨x, by
        have := congrFun h w
        change (k w >>= f) = (k w >>= g) at this
        rw [hk] at this
        exact this⟩
    | .error b => .error b

lemma eqLift_fac {W : KleisliCat M} (k : W ⟶ X) (h : k ≫ f = k ≫ g) :
    eqLift f g k h ≫ eqι f g = k := by
  funext w
  show (eqLift f g k h w >>= eqι f g) = k w
  unfold eqLift
  split
  · next x hk => exact hk.symm
  · next b hk => exact hk.symm

def eqIsLimit : IsLimit (eqFork f g) :=
  Fork.IsLimit.mk _ (fun s => eqLift f g s.ι s.condition)
    (fun s => eqLift_fac f g s.ι s.condition)
    (fun s m hm => by
      funext w
      have hw := congrFun hm w
      change (m w >>= eqι f g) = s.ι w at hw
      unfold eqLift
      split
      · next x hk =>
          rcases hmw : (m w : M (EqObj f g)) with b | e
          · rw [hmw] at hw; rw [← hw] at hk; cases hk
          · rw [hmw] at hw; rw [← hw] at hk
            have : e.1 = x := by cases hk; rfl
            subst this; rfl
      · next b hk =>
          rcases hmw : (m w : M (EqObj f g)) with b' | e
          · rw [hmw] at hw; rw [← hw] at hk; cases hk; rfl
          · rw [hmw] at hw; rw [← hw] at hk; cases hk)

instance hasLim : HasLimit (parallelPair f g) := ⟨⟨⟨eqFork f g, eqIsLimit f g⟩⟩⟩

end Eq

instance hasEq : HasEqualizers (KleisliCat M) :=
  hasEqualizers_of_hasLimit_parallelPair _

end OMA.W268K

namespace OMA.W268K

open CategoryTheory CategoryTheory.Limits

abbrev TT : Monad Type := ofTypeMonad M

def termAlg : TT.Algebra where
  A := PUnit
  a := TypeCat.ofHom (fun _ => PUnit.unit)
  unit := by ext x
  assoc := by ext x

instance (B : TT.Algebra) : Subsingleton (B ⟶ termAlg) :=
  ⟨fun u v => by ext x; rfl⟩

lemma noEquiv : IsEmpty (Kleisli TT ≌ TT.Algebra) := by
  constructor
  intro e
  let K : Kleisli TT := Kleisli.mk TT PUnit
  let φ : K ⟶ e.inverse.obj termAlg := ⟨TypeCat.ofHom (fun _ => (Except.error true : M _))⟩
  let ψ : K ⟶ e.inverse.obj termAlg := ⟨TypeCat.ofHom (fun _ => (Except.error false : M _))⟩
  have h : φ = ψ := (e.toAdjunction.homEquiv K termAlg).symm.injective (Subsingleton.elim _ _)
  have h2 := congrArg (fun χ : K ⟶ e.inverse.obj termAlg => (χ.of PUnit.unit : M _)) h
  change (Except.error true : M (e.inverse.obj termAlg).of) = Except.error false at h2
  injection h2 with h3
  cases h3

end OMA.W268K

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_320756.main := by
  refine ⟨Type, inferInstance, OMA.W268K.TT, ?_, OMA.W268K.noEquiv⟩
  have := OMA.W268K.hasEq
  exact Adjunction.hasLimitsOfShape_of_equivalence (kleisliCatEquivKleisli OMA.W268K.M).inverse

