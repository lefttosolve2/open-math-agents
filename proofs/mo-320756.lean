import OMAStatements.S_mo_320756
import Mathlib

open OMA.S_mo_320756

/-!
Example: the exception monad `X ↦ E ⊕ X` on `Type` with `E = Fin 2` (Lean's `Except (Fin 2)`).
Its Kleisli category has equalizers: the equalizer of `f g : X → E ⊕ Y` is the subtype
`{x // f x = g x}` with the inclusion. It has no terminal object, since there are two distinct
Kleisli maps `PUnit → E ⊕ K` (the two errors) into any object `K`. The Eilenberg–Moore category is
complete (limits are created by the forgetful functor), so it has a terminal object; an
equivalence would carry it to a terminal object of the Kleisli category.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_320756


abbrev E := Fin 2

abbrev TT : Monad Type := ofTypeMonad (Except E)

def ap {P Q : Kleisli TT} (φ : P ⟶ Q) (p : P.of) : Except E Q.of := φ.of p

def km {P Q : Kleisli TT} (u : P.of → Except E Q.of) : P ⟶ Q := ⟨↾u⟩

lemma ap_km {P Q : Kleisli TT} (u : P.of → Except E Q.of) (p : P.of) : ap (km u) p = u p := rfl

lemma ap_comp {P Q R : Kleisli TT} (a : P ⟶ Q) (b : Q ⟶ R) (p : P.of) :
    ap (a ≫ b) p = Except.bind (ap a p) (ap b) := by
  change joinM (Functor.map (ap b) (ap a p)) = _
  cases ap a p <;> rfl

lemma kext {P Q : Kleisli TT} {a b : P ⟶ Q} (h : ∀ p, ap a p = ap b p) : a = b := by
  apply Kleisli.hom_ext
  ext p
  exact h p

def liftAux {X Y : Type} (f g : X → Except E Y) :
    (r : Except E X) → Except.bind r f = Except.bind r g → Except E {x // f x = g x}
  | .error e, _ => .error e
  | .ok x, hx => .ok ⟨x, hx⟩

lemma liftAux_fac {X Y : Type} (f g : X → Except E Y) (r : Except E X) (hr) :
    Except.bind (liftAux f g r hr) (fun z => Except.ok z.val) = r := by
  cases r <;> rfl

lemma liftAux_unique {X Y : Type} (f g : X → Except E Y) (r : Except E X) (hr)
    (r' : Except E {x // f x = g x}) (h : Except.bind r' (fun z => Except.ok z.val) = r) :
    liftAux f g r hr = r' := by
  cases r' with
  | error e => subst h; rfl
  | ok z => subst h; rfl

section Eq
variable {X Y : Kleisli TT} (f g : X ⟶ Y)

def Zo : Kleisli TT := Kleisli.mk TT {x : X.of // ap f x = ap g x}

def ι : Zo f g ⟶ X := km fun z => Except.ok z.val

lemma ι_cond : ι f g ≫ f = ι f g ≫ g := by
  apply kext
  intro z
  rw [ap_comp, ap_comp]
  exact z.2

def fk : Fork f g := Fork.ofι (ι f g) (ι_cond f g)

def fkLift (s : Fork f g) : s.pt ⟶ (fk f g).pt :=
  km fun w => liftAux (ap f) (ap g) (ap s.ι w) (by
      have := congrArg (fun φ => ap φ w) s.condition
      simpa only [ap_comp] using this)

def fkIsLimit : IsLimit (fk f g) :=
  Fork.IsLimit.mk _ (fkLift f g)
    (fun s => by
      apply kext
      intro w
      rw [ap_comp]
      exact liftAux_fac _ _ _ _)
    (fun s m hm => by
      apply kext
      intro w
      have := congrArg (fun φ => ap φ w) hm
      simp only [ap_comp] at this
      exact (liftAux_unique _ _ _ _ _ this).symm)

instance : HasLimit (parallelPair f g) := ⟨⟨⟨fk f g, fkIsLimit f g⟩⟩⟩

end Eq

instance : HasEqualizers (Kleisli TT) :=
  hasEqualizers_of_hasLimit_parallelPair _


noncomputable instance : HasLimits TT.Algebra :=
  hasLimits_of_hasLimits_createsLimits (Monad.forget TT)

def K1 : Kleisli TT := Kleisli.mk TT PUnit

lemma no_terminal (K : Kleisli TT) (hK : IsTerminal K) : False := by
  have h := hK.hom_ext (km (P := K1) fun _ => Except.error 0) (km fun _ => Except.error 1)
  have h2 : (Except.error 0 : Except E K.of) = Except.error 1 :=
    congrArg (fun φ => ap φ PUnit.unit) h
  exact absurd (Except.error.inj h2) (by decide)

lemma not_equiv : IsEmpty (Kleisli TT ≌ TT.Algebra) :=
  ⟨fun e => no_terminal _ (terminalIsTerminal.isTerminalObj e.inverse)⟩

end OMA.P_mo_320756

open OMA.P_mo_320756 in
theorem OMA.solution : type_of% @OMA.S_mo_320756.main :=
  ⟨Type, inferInstance, TT, inferInstance, not_equiv⟩
