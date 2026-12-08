import Mathlib

/-!
# Categorizing epimorphisms in $\mathscr{L}ex(\mathcal{B}^{Str},\mathsf{Set}_*)$

Source: https://mathoverflow.net/questions/158936
Credit: @SirMacke

Question (Stahl). Let `𝓑` be an `𝔽₁`-linear (Belian) category: pointed, balanced, with finite
products, kernels and cokernels, and such that every morphism with zero cokernel is an
epimorphism. A morphism `f` is *strong* if the natural map `coim f → im f` (from
`coker (ker f)` to `ker (coker f)`) is an isomorphism; `𝓑^Str` is the subcategory with the same
objects whose morphisms are the strong morphisms. Let `Lex(𝓑^Str, Set_*)` be the category of
left exact (finite-limit preserving) functors `𝓑^Str → Set_*`, a full subcategory of
`Fun(𝓑^Str, Set_*)`. Does there exist a (full) subcategory `𝓜` with
`Lex ⊆ 𝓜 ⊆ Fun` such that a morphism `L₁ → L₂` of left exact functors is an epimorphism in `Lex`
if and only if its cokernel `C` in `Fun` is torsion, i.e. `Hom_Fun(C, M) = {0}` for all `M ∈ 𝓜`?

`main` states the affirmative answer: for every `𝔽₁`-linear category `𝓑` such a `𝓜` exists.

Formalization notes.
* Pointed: `HasZeroObject` together with its (necessarily unique) zero morphisms
  `HasZeroMorphisms`. Balanced: Mathlib's `Balanced`. Finite products, kernels, cokernels:
  `HasFiniteProducts`, `HasKernels`, `HasCokernels`. "Zero cokernel" is `IsZero (cokernel f)`
  (equivalently `cokernel.π f = 0`, as `cokernel.π f` is epi).
* Strong: `IsIso (Abelian.coimageImageComparison f)`, Mathlib's canonical map
  `cokernel (kernel.ι f) ⟶ kernel (cokernel.π f)`.
* `𝓑^Str` is Mathlib's `WideSubcategory` of the strong morphisms. Building it needs identities
  and composites of strong morphisms to be strong (`IsMultiplicative`); the source asserts that
  `𝓑^Str` is a category, and this is taken as a hypothesis.
* `Set_*` is Mathlib's `Pointed`; `Fun` is the functor category `𝓑^Str ⥤ Pointed`, and `Lex` is
  Mathlib's `LeftExactFunctor` (`PreservesFiniteLimits`), a full subcategory, in which
  `Epi` is taken.
* `𝓜` is a full subcategory of `Fun`, given by a predicate on its objects containing every
  left exact functor (only its objects matter for torsion, since `Hom_Fun` is used).
* The zero morphism `F ⟶ G` in `Fun` sends everything to the base points (`IsZeroHom`).
  The cokernel `C` of `α : L₁ ⟶ L₂` in `Fun` (computed objectwise: collapse the image of `α`
  to the base point) is used through its universal property: `Hom_Fun(C, M) = {0}` iff every
  `β : L₂ ⟶ M` with `α ≫ β = 0` is zero.
* The extra wish that `𝓜` be a Serre subcategory is explicitly "not necessarily required" in
  the source and is not imposed; the second ("nice" characterization) question is informal.
-/

namespace OMA.S_mo_158936

open CategoryTheory CategoryTheory.Limits

universe v u w

/-- A morphism is strong if the natural map `coim f ⟶ im f` is an isomorphism. -/
def strong (B : Type u) [Category.{v} B] [HasZeroMorphisms B] [HasKernels B] [HasCokernels B] :
    MorphismProperty B :=
  fun _ _ f => IsIso (Abelian.coimageImageComparison f)

/-- A natural transformation of `Pointed`-valued functors is zero if it sends everything to the
base points. -/
def IsZeroHom {J : Type*} [Category J] {F G : J ⥤ Pointed.{w}} (β : F ⟶ G) : Prop :=
  ∀ (X : J) (x : F.obj X), β.app X x = (G.obj X).point

theorem main :
    ∀ (B : Type u) [Category.{v} B] [HasZeroMorphisms B] [HasZeroObject B] [Balanced B]
      [HasFiniteProducts B] [HasKernels B] [HasCokernels B],
      (∀ {X Y : B} (f : X ⟶ Y), IsZero (cokernel f) → Epi f) →
      ∀ [(strong B).IsMultiplicative],
      ∃ 𝓜 : (WideSubcategory (strong B) ⥤ Pointed.{w}) → Prop,
        (∀ F : WideSubcategory (strong B) ⥤ Pointed.{w}, PreservesFiniteLimits F → 𝓜 F) ∧
        ∀ (L₁ L₂ : WideSubcategory (strong B) ⥤ₗ Pointed.{w}) (α : L₁ ⟶ L₂),
          Epi α ↔
            ∀ (M : WideSubcategory (strong B) ⥤ Pointed.{w}), 𝓜 M →
              ∀ β : L₂.obj ⟶ M, IsZeroHom (α.hom ≫ β) → IsZeroHom β := by
  sorry

end OMA.S_mo_158936
