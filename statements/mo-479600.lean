import Mathlib

/-!
# Exact categories admitting a forgetful functor to finite-dimensional vector spaces

Source: https://mathoverflow.net/questions/479600

Let `A` be an essentially small `ℂ`-linear abelian category with finite-dimensional
morphism spaces, and let `B` be a full additive subcategory of `A` such that:
(a) `B` has finite length, meaning that for every object `Y` of `B`, filtrations of `Y`
    in `A` whose successive quotients lie in `B` have bounded finite length;
(b) every object `X` of `A` admits a canonical functorial short exact sequence
    `0 → X₀ → X → X₁ → 0` with `X₁` in `B` and `Hom(X₀, Y) = 0` for all `Y` in `B`
    (in particular `Hom(X₀, X₁) = 0`, forming a torsion pair with torsion-free class `B`).

The question asks whether `B` always admits an exact and faithful `ℂ`-linear functor to
the category of finite-dimensional `ℂ`-vector spaces, where exactness means sending every
short exact sequence in `A` whose terms lie in `B` to a short exact sequence.
-/

namespace OMA.S_mo_479600

open CategoryTheory CategoryTheory.Limits

/-- A replete full additive subcategory of `A`: closed under isomorphisms, containing
zero objects, and closed under binary biproducts. -/
def IsFullAdditiveSubcategory {A : Type 1} [Category.{0} A] [Abelian A]
    (B : ObjectProperty A) : Prop :=
  B.IsClosedUnderIsomorphisms ∧
  (∀ Z : A, IsZero Z → B Z) ∧
  (∀ X Y : A, B X → B Y → B (X ⊞ Y))

/-- Condition (a): for every object `Y` of `B`, strict filtrations of `Y` in `A` whose
successive quotients lie in `B` have finite bounded length. -/
def HasFiniteBLength {A : Type 1} [Category.{0} A] [Abelian A]
    (B : ObjectProperty A) : Prop :=
  ∀ Y : A, B Y → ∃ N : ℕ,
    ∀ (n : ℕ) (E : Fin (n + 1) → A) (step : ∀ i : Fin n, E i.castSucc ⟶ E i.succ),
      IsZero (E 0) →
      Nonempty (E (Fin.last n) ≅ Y) →
      (∀ i : Fin n, Mono (step i) ∧ ¬ IsIso (step i) ∧ B (cokernel (step i))) →
      n ≤ N

/-- Condition (b): a canonical functorial short exact filtration `0 → X₀ → X → X₁ → 0`
with `X₁` in `B` and vanishing morphisms from `X₀` into `B` (in particular
`Hom(X₀, X₁) = 0`). -/
def HasFunctorialFiltration {A : Type 1} [Category.{0} A] [Preadditive A] [Linear ℂ A]
    (B : ObjectProperty A) : Prop :=
  ∃ (F₀ F₁ : A ⥤ A) (_ : F₀.Additive) (_ : F₁.Additive) (_ : F₀.Linear ℂ) (_ : F₁.Linear ℂ)
    (ι : F₀ ⟶ 𝟭 A) (π : 𝟭 A ⟶ F₁) (w : ∀ X : A, ι.app X ≫ π.app X = 0),
    (∀ X : A, (ShortComplex.mk (ι.app X) (π.app X) (w X)).ShortExact) ∧
    (∀ X : A, B (F₁.obj X)) ∧
    (∀ X Y : A, B Y → Subsingleton (F₀.obj X ⟶ Y))

/-- Existence of a `ℂ`-linear faithful functor `F : B ⥤ FGModuleCat ℂ` mapping every
short exact sequence in `A` with terms in `B` to a short exact sequence of
finite-dimensional `ℂ`-vector spaces. -/
def AdmitsExactFaithfulFunctor {A : Type 1} [Category.{0} A] [Preadditive A] [Linear ℂ A]
    (B : ObjectProperty A) : Prop :=
  ∃ (F : B.FullSubcategory ⥤ FGModuleCat.{0} ℂ) (_ : F.Additive) (_ : F.Linear ℂ)
    (_ : F.Faithful),
    ∀ (X Y Z : B.FullSubcategory) (f : X ⟶ Y) (g : Y ⟶ Z)
      (w : B.ι.map f ≫ B.ι.map g = 0),
      (ShortComplex.mk (B.ι.map f) (B.ι.map g) w).ShortExact →
      ∃ wF : F.map f ≫ F.map g = 0,
        (ShortComplex.mk (F.map f) (F.map g) wF).ShortExact

theorem main :
    ∀ (A : Type 1) [Category.{0} A] [EssentiallySmall.{0} A]
      [Preadditive A] [Linear ℂ A] [Abelian A],
      (∀ X Y : A, FiniteDimensional ℂ (X ⟶ Y)) →
      ∀ (B : ObjectProperty A),
        IsFullAdditiveSubcategory B →
        HasFiniteBLength B →
        HasFunctorialFiltration B →
        AdmitsExactFaithfulFunctor B := by
  sorry

end OMA.S_mo_479600
