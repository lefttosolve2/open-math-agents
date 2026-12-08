import Mathlib

/-!
# Pullback along a Lax Functor

Source: https://mathoverflow.net/questions/254370
Credit: @bufoproover

In the 2-category of bicategories, lax functors and transformations, does
some cospan C → E ← D of 2-categories have no 2-pullback? In particular,
can this happen when one leg is genuinely lax and the other is pseudo?
The failure of the usual construction, which would need to invert lax
composition constraints, does not by itself give such a counterexample.

Here the transformations are icons: the functors agree on objects and
the cells on 1-morphisms satisfy naturality, unit and composition
compatibility. An icon is invertible when every one of its cells is
invertible. The three members of the cospan are strict 2-categories, but
the prospective pullback and the test objects range over all bicategories
at the fixed, arbitrary object, 1-morphism and 2-morphism universe levels.
Lax functors need not preserve identities strictly. The pseudo leg is a
lax functor whose unit and composition constraints are invertible.

A 2-pullback is taken in the bipullback sense: it is a cone with an
invertible comparison icon for which the canonical comparison on each
hom-category is fully faithful and essentially surjective. A morphism of
cones is a pair of icons on the legs commuting with the comparison icons.
Thus the comparison must give a unique lift of each such morphism between
image cones, and every cone must be isomorphic to an image cone.
-/

namespace OMA.S_mo_254370

open CategoryTheory

variable {B : Type*} [Bicategory B]

abbrev CellOver {a b a' b' : B} (f : a ⟶ b) (g : a' ⟶ b') :=
  Σ' p : a = a', Σ' q : b = b', f ⟶ Quiver.homOfEq g p.symm q.symm

def CellOver.ofHom {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : CellOver f g :=
  ⟨rfl, rfl, η⟩

def CellOver.unit {a b : B} (p : a = b) : CellOver (𝟙 a) (𝟙 b) := by
  cases p
  exact ⟨rfl, rfl, 𝟙 (𝟙 a)⟩

def CellOver.comp {a b a' b' a'' b'' : B}
    {f : a ⟶ b} {g : a' ⟶ b'} {h : a'' ⟶ b''}
    (η : CellOver f g) (θ : CellOver g h) : CellOver f h := by
  rcases η with ⟨rfl, rfl, η⟩
  rcases θ with ⟨rfl, rfl, θ⟩
  exact ⟨rfl, rfl, η ≫ θ⟩

def CellOver.hcomp {a b c a' b' c' : B}
    {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (η : CellOver f f') (θ : CellOver g g') : CellOver (f ≫ g) (f' ≫ g') := by
  rcases η with ⟨rfl, rfl, η⟩
  rcases θ with ⟨_, rfl, θ⟩
  exact ⟨rfl, rfl, Bicategory.whiskerRight η g ≫ Bicategory.whiskerLeft f' θ⟩

def CellOver.map {T : Type*} [Bicategory T] (H : LaxFunctor B T)
    {a b a' b' : B} {f : a ⟶ b} {g : a' ⟶ b'} (η : CellOver f g) :
    CellOver (H.map f) (H.map g) := by
  rcases η with ⟨rfl, rfl, η⟩
  exact ⟨rfl, rfl, H.map₂ η⟩

def CellOver.IsInvertible {a b a' b' : B} {f : a ⟶ b} {g : a' ⟶ b'}
    (η : CellOver f g) : Prop :=
  IsIso η.2.2

variable {X : Type*} {Y : Type*} [Bicategory X] [Bicategory Y]

abbrev IconCells (F G : LaxFunctor X Y) :=
  ∀ (a b : X) (f : a ⟶ b), CellOver (F.map f) (G.map f)

def IsIcon (F G : LaxFunctor X Y) (α : IconCells F G) : Prop :=
  (∀ (a b : X) (f g : a ⟶ b) (η : f ⟶ g),
    CellOver.comp (CellOver.ofHom (F.map₂ η)) (α a b g) =
      CellOver.comp (α a b f) (CellOver.ofHom (G.map₂ η))) ∧
  (∀ a : X,
    CellOver.comp (CellOver.ofHom (F.mapId a)) (α a a (𝟙 a)) =
      CellOver.comp (CellOver.unit (α a a (𝟙 a)).1) (CellOver.ofHom (G.mapId a))) ∧
  (∀ (a b c : X) (f : a ⟶ b) (g : b ⟶ c),
    CellOver.comp (CellOver.ofHom (F.mapComp f g)) (α a c (f ≫ g)) =
      CellOver.comp (CellOver.hcomp (α a b f) (α b c g))
        (CellOver.ofHom (G.mapComp f g)))

abbrev Icon (F G : LaxFunctor X Y) :=
  {α : IconCells F G // IsIcon F G α}

variable {C : Type*} {D : Type*} {E : Type*}
  [Bicategory C] [Bicategory D] [Bicategory E]

abbrev ConeData (F : LaxFunctor C E) (G : LaxFunctor D E) (A : Type*) [Bicategory A] :=
  Σ p : LaxFunctor A C, Σ q : LaxFunctor A D, IconCells (p.comp F) (q.comp G)

def IsPseudoCone (F : LaxFunctor C E) (G : LaxFunctor D E)
    (s : ConeData F G X) : Prop :=
  IsIcon (s.1.comp F) (s.2.1.comp G) s.2.2 ∧
    ∀ (a b : X) (f : a ⟶ b), (s.2.2 a b f).IsInvertible

abbrev ConeHom (F : LaxFunctor C E) (G : LaxFunctor D E)
    (s t : ConeData F G X) :=
  {m : Icon s.1 t.1 × Icon s.2.1 t.2.1 //
    ∀ (a b : X) (f : a ⟶ b),
      CellOver.comp (CellOver.map F (m.1.val a b f)) (t.2.2 a b f) =
        CellOver.comp (s.2.2 a b f) (CellOver.map G (m.2.val a b f))}

def precomposeCone (F : LaxFunctor C E) (G : LaxFunctor D E)
    {P : Type*} [Bicategory P] (s : ConeData F G P)
    (H : LaxFunctor X P) : ConeData F G X :=
  ⟨H.comp s.1, H.comp s.2.1, fun a b f => s.2.2 (H.obj a) (H.obj b) (H.map f)⟩

def IsBipullback.{w, v, u} {C D E P : Type u}
    [Bicategory.{w, v} C] [Bicategory.{w, v} D]
    [Bicategory.{w, v} E] [Bicategory.{w, v} P]
    (F : LaxFunctor C E) (G : LaxFunctor D E) (s : ConeData F G P) : Prop :=
  IsPseudoCone F G s ∧
    ∀ (A : Type u) (bA : Bicategory.{w, v} A),
      letI : Bicategory.{w, v} A := bA
      (∀ t : ConeData F G A, IsPseudoCone F G t →
        ∃ (H : LaxFunctor A P) (m : ConeHom F G (precomposeCone F G s H) t),
          (∀ (a b : A) (f : a ⟶ b), (m.val.1.val a b f).IsInvertible) ∧
          (∀ (a b : A) (f : a ⟶ b), (m.val.2.val a b f).IsInvertible)) ∧
      (∀ (H K : LaxFunctor A P)
          (m : ConeHom F G (precomposeCone F G s H) (precomposeCone F G s K)),
        ∃! α : Icon H K,
          ∀ (a b : A) (f : a ⟶ b),
            CellOver.map s.1 (α.val a b f) = m.val.1.val a b f ∧
            CellOver.map s.2.1 (α.val a b f) = m.val.2.val a b f)

universe u v w

theorem main : ∃ (C D E : Type u) (bC : Bicategory.{w, v} C)
      (bD : Bicategory.{w, v} D) (bE : Bicategory.{w, v} E),
      letI : Bicategory.{w, v} C := bC
      letI : Bicategory.{w, v} D := bD
      letI : Bicategory.{w, v} E := bE
      ∃ (_ : Bicategory.Strict C) (_ : Bicategory.Strict D) (_ : Bicategory.Strict E)
        (F : LaxFunctor C E) (G : LaxFunctor D E),
        ¬ Nonempty (LaxFunctor.PseudoCore F) ∧
        Nonempty (LaxFunctor.PseudoCore G) ∧
        ¬ (∃ (P : Type u) (bP : Bicategory.{w, v} P),
          letI : Bicategory.{w, v} P := bP
          ∃ s : ConeData F G P, IsBipullback F G s) := by
  sorry

end OMA.S_mo_254370
