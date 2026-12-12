import Mathlib

/-!
# Which locally ringed spaces are schemifiable?

Source https://mathoverflow.net/questions/242568 (Alex Mennen).
Formalization by Lozio.

An intrinsic categorical test, with no restriction on the locally ringed
space or on the target schemes. First seek a map f to a scheme S through
which every scheme-valued map factors, without asking for uniqueness.
In the monoid of endomorphisms fixing f, test pairwise equalization and
existence of a minimal principal ideal under precomposition. The second
condition is automatic for a finite stabilizer.

The test works for any such weakly universal f. For any minimal generator
e, the equalizer of e and the identity in schemes provides a schemification.
-/

namespace OMA.S_mo_242568

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

abbrev U := Scheme.forgetToLocallyRingedSpace.{u}

variable {X : LocallyRingedSpace.{u}} {S : Scheme.{u}}

def Universal (f : X ⟶ U.obj S) : Prop :=
  ∀ (T : Scheme.{u}) (g : X ⟶ U.obj T), ∃! h : S ⟶ T, f ≫ U.map h = g

def Schemifiable (X : LocallyRingedSpace.{u}) : Prop :=
  ∃ (S : Scheme.{u}) (f : X ⟶ U.obj S), Universal f

def Weak (f : X ⟶ U.obj S) : Prop :=
  ∀ (T : Scheme.{u}) (g : X ⟶ U.obj T), ∃ h : S ⟶ T, f ≫ U.map h = g

def stabilizer (f : X ⟶ U.obj S) : Set (S ⟶ S) :=
  {u | f ≫ U.map u = f}

def principal (f : X ⟶ U.obj S) (e : S ⟶ S) : Set (S ⟶ S) :=
  {v | ∃ u ∈ stabilizer f, u ≫ e = v}

def MinimalGenerator (f : X ⟶ U.obj S) (e : S ⟶ S) : Prop :=
  e ∈ stabilizer f ∧ ∀ z ∈ stabilizer f, principal f z ⊆ principal f e →
    principal f e ⊆ principal f z

def PairTest (f : X ⟶ U.obj S) : Prop :=
  ∀ (T : Scheme.{u}) (g h : S ⟶ T), f ≫ U.map g = f ≫ U.map h →
    ∃ z ∈ stabilizer f, z ≫ g = z ≫ h

theorem main :
    ∀ X : LocallyRingedSpace.{u},
      (Schemifiable X ↔ ∃ (S : Scheme.{u}) (f : X ⟶ U.obj S),
        Weak f ∧ PairTest f ∧ ∃ e, MinimalGenerator f e) ∧
      ∀ (S : Scheme.{u}) (f : X ⟶ U.obj S), Weak f →
        (Schemifiable X ↔ PairTest f ∧ ∃ e, MinimalGenerator f e) ∧
        ((stabilizer f).Finite → (Schemifiable X ↔ PairTest f)) ∧
        (PairTest f → ∀ e, MinimalGenerator f e → e ≫ e = e ∧
          ∃ i : X ⟶ U.obj (equalizer e (𝟙 S)),
            i ≫ U.map (equalizer.ι e (𝟙 S)) = f ∧ Universal i) := by
  sorry

end OMA.S_mo_242568
