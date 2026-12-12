import Mathlib

/-!
# Which adjunctions give polynomial monads?

Source: https://mathoverflow.net/questions/304958
Credit: @czm111111

Use ordinary one-sorted (non-symmetric) polynomials. In a locally
cartesian closed base the generalized elements of the extension of
p : E → B at X, in context Y, are a shape b : Y → B and a map
Y ×_B E → X, naturally in both variables. We use this universal
property, which also makes sense with just pullbacks. Compare
Gambino and Kock, Polynomial functors and polynomial monads, §1–2.

We distinguish a polynomial underlying functor from a polynomial monad
(the latter requires cartesian unit and multiplication). There are
tests on maps between free objects. In particular the tests involving
the monad structure require only maps to the free object on 1 and
substitution by the counit, not arbitrary naturality squares.

For a domain viewed as a poset we assume an actual adjunction. Binary
meet and join preservation alone need not supply one. The left adjoints
in the requested subset are precisely the order embeddings under the
cartesian convention. For the underlying-functor convention, cut down
to a principal ideal, then order embed. No Heyting implication or global
binary meets are required. As usual the one-sorted description uses a
terminal object. The cartesian unit test alone works even without it.
-/

namespace OMA.S_mo_304958

open CategoryTheory CategoryTheory.Limits

universe v w u t

section
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {D : Type t} [Category.{w} D]

abbrev Code {E B : C} (p : E ⟶ B) (Y X : C) :=
  Σ b : Y ⟶ B, (pullback b p ⟶ X)

noncomputable def relabel {E B X Z Y : C} {p : E ⟶ B} (c : Code p Y X) (g : X ⟶ Z) :
    Code p Y Z := ⟨c.1, c.2 ≫ g⟩

noncomputable def reindex {E B Y W X : C} {p : E ⟶ B} (f : W ⟶ Y) (c : Code p Y X) :
    Code p W X :=
  ⟨f ≫ c.1, pullback.map (f ≫ c.1) p c.1 p f (𝟙 E) (𝟙 B)
    (Category.comp_id _) (by simp) ≫ c.2⟩

def Polynomial (T : C ⥤ C) : Prop :=
  ∃ (E B : C) (p : E ⟶ B) (e : ∀ Y X, (Y ⟶ T.obj X) ≃ Code p Y X),
    (∀ {Y X Z} (a : Y ⟶ T.obj X) (g : X ⟶ Z),
      e Y Z (a ≫ T.map g) = relabel (e Y X a) g) ∧
    (∀ {W Y X} (f : W ⟶ Y) (a : Y ⟶ T.obj X),
      e W X (f ≫ a) = reindex f (e Y X a))

def FreeArities (L : C ⥤ D) : Prop :=
  ∃ (E B : C) (p : E ⟶ B) (e : ∀ Y X, (L.obj Y ⟶ L.obj X) ≃ Code p Y X),
    (∀ {Y X Z} (a : L.obj Y ⟶ L.obj X) (g : X ⟶ Z),
      e Y Z (a ≫ L.map g) = relabel (e Y X a) g) ∧
    (∀ {W Y X} (f : W ⟶ Y) (a : L.obj Y ⟶ L.obj X),
      e W X (L.map f ≫ a) = reindex f (e Y X a))

def Cart {F G : C ⥤ C} (α : F ⟶ G) : Prop :=
  ∀ {X Z : C} (f : X ⟶ Z), IsPullback (F.map f) (α.app X) (α.app Z) (G.map f)

def PolynomialMonad (M : CategoryTheory.Monad C) : Prop :=
  Polynomial M.toFunctor ∧ Cart M.η ∧ Cart M.μ

variable [HasTerminal C]

/-- Recover exactly the base maps among the free maps by forgetting labels. -/
def PureMaps (L : C ⥤ D) : Prop :=
  ∀ (Y X : C) (v : L.obj Y ⟶ L.obj X),
    v ≫ L.map (terminal.from X) = L.map (terminal.from Y) →
      ∃! f : Y ⟶ X, L.map f = v

/-- Lift a labelled composite uniquely along an unlabelled substitution. -/
def Substitution {L : C ⥤ D} {R : D ⥤ C} (j : L ⊣ R) : Prop :=
  ∀ (Y X : C) (b : L.obj Y ⟶ L.obj (R.obj (L.obj (⊤_ C))))
    (v : L.obj Y ⟶ L.obj X),
    b ≫ j.counit.app (L.obj (⊤_ C)) = v ≫ L.map (terminal.from X) →
      ∃! h : L.obj Y ⟶ L.obj (R.obj (L.obj X)),
        h ≫ L.map (R.map (L.map (terminal.from X))) = b ∧
        h ≫ j.counit.app (L.obj X) = v
end

section
variable {A : Type u} [PartialOrder A]

def Reflects (f : A → A) : Prop := ∀ x y, f x ≤ f y ↔ x ≤ y

def CartUnit (T : A → A) : Prop :=
  ∀ x y, x ≤ y → ∀ z, z ≤ y → z ≤ T x → z ≤ x

def CartMul (T : A → A) : Prop :=
  ∀ x y, x ≤ y → ∀ z, z ≤ T (T y) → z ≤ T x → z ≤ T (T x)

def Fiber (y b r : A) : Prop := r ≤ y ∧ r ≤ b ∧ ∀ z, z ≤ y → z ≤ b → z ≤ r

/-- An arity b ≤ a. Over each y ≤ a the fiber must exist, and the
label lives in Hom(y ×_a b, x). -/
def ThinPolynomial (T : A → A) : Prop :=
  ∃ a b : A, b ≤ a ∧ (∀ y, y ≤ a → ∃ r, Fiber y b r) ∧
    (∀ x y, y ≤ T x ↔ y ≤ a ∧ ∃ r, Fiber y b r ∧ r ≤ x)

def Cut (f : A → A) : Prop :=
  ∃ b : A, (∀ y, ∃ r, Fiber y b r ∧ f y = f r) ∧
    (∀ r s, r ≤ b → s ≤ b → f r ≤ f s → r ≤ s)
end

theorem main :
    (∀ {C : Type u} [Category.{v} C] [HasPullbacks C] [HasTerminal C]
       {D : Type t} [Category.{w} D] {L : C ⥤ D} {R : D ⥤ C} (j : L ⊣ R),
      (Polynomial (L ⋙ R) ↔ FreeArities L) ∧
      (PolynomialMonad j.toMonad ↔ FreeArities L ∧ PureMaps L ∧ Substitution j) ∧
      (Cart j.unit → L.Faithful)) ∧
    (∀ {A : Type u} [PartialOrder A] {f g : A → A}, GaloisConnection f g →
      (CartUnit (g ∘ f) ↔ Reflects f) ∧
      (Reflects f ↔ ∀ x, g (f x) = x)) ∧
    (∀ {A : Type u} [PartialOrder A] [OrderTop A] {f g : A → A}, GaloisConnection f g →
      (ThinPolynomial (g ∘ f) ↔ Cut f) ∧
      ((ThinPolynomial (g ∘ f) ∧ CartUnit (g ∘ f) ∧ CartMul (g ∘ f)) ↔ Reflects f)) ∧
    (∀ {A : Type u} [HeytingAlgebra A] (b : A),
      let f := fun x => x ⊓ b
      let g := fun x => b ⇨ x
      GaloisConnection f g ∧
      (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧
      (∀ x y, f (x ⊔ y) = f x ⊔ f y) ∧
      ThinPolynomial (g ∘ f) ∧ (CartUnit (g ∘ f) ↔ b = ⊤)) := by
  sorry

end OMA.S_mo_304958
