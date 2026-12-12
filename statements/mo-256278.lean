import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Sites.Descent.DescentData
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Descent for Dualizable Modules

Source: https://mathoverflow.net/questions/256278
(Jonathan Beardsley, 2016, question text CC BY-SA 3.0)
Credit: @tangledlevels

The post recalls that a pure morphism of commutative rings `φ : A → B` is of effective
descent for the stack of modules: `Mod(A)` is the 2-limit of the truncated cosimplicial
diagram `Mod(B) ⇉ Mod(B ⊗_A B) ⇛ Mod(B ⊗_A B ⊗_A B)`. It then asks what happens when
`Mod(-)` is replaced by the stack `Mod^fin(-)` of dualizable (finitely generated and
projective) modules. The asker believes that dualizability descends along at least faithfully
flat ring maps, which would make faithfully flat maps of effective descent for `Mod^fin(-)`;
presumes that more maps are of effective descent for `Mod^fin(-)` than for `Mod(-)`; and asks
whether this question has been addressed or solved.

Reading. Making the replacement in the first sentence of the post gives conjunct 1 of `main`;
the presumption, reading more maps as a strictly larger class of ring maps, gives 2:
1. every pure morphism is of effective descent for `Mod^fin(-)` (this contains the
   faithfully flat case, since faithfully flat maps are pure: Stacks, Tag 08WP);
2. every effective descent morphism for `Mod(-)` is one for `Mod^fin(-)`, and some ring map is
   of effective descent for `Mod^fin(-)` but not for `Mod(-)`.
The descent of dualizability is offered in the post as a route to the faithfully flat case,
whose stated consequence is contained in 1, so it is not a separate conjunct. The post proposes
no characterisation of the effective descent morphisms for `Mod^fin(-)`, so none is stated.
The reference request itself is not a mathematical statement.

Conventions.
* Rings and their modules live in one universe `u`; ring maps are morphisms of `CommRingCat`.
* Pure means universally injective (Stacks, Definition 35.4.5, Tag 08WL): `m ↦ 1 ⊗ m` from
  `M` to `B ⊗_A M` is injective for every `A`-module `M`. Testing modules in universe `u`
  suffices, because universal injectivity is tested by finitely presented modules
  (Stacks, Tag 058K).
* Descent data are Mathlib's `Pseudofunctor.DescentData` for the pseudofunctor sending a ring
  to its module category, with extension of scalars as pullback, relative to the single
  morphism `Spec B → Spec A` (the arrow `φ.op` of `CommRingCatᵒᵖ`). Fibre products in
  `CommRingCatᵒᵖ` are tensor products (`CommRingCat.pushoutCoconeIsColimit`), so by
  `Pseudofunctor.DescentData'.descentDataEquivalence` these are the usual descent data on
  `B ⊗_A B` with cocycle condition on `B ⊗_A B ⊗_A B` (Stacks, Section 35.4, Tag 08WE), that
  is, objects of the 2-limit in the question.
* `φ` is of effective descent for `Mod(-)` when the comparison functor
  `Mod(A) ⥤ DescentData` is an equivalence (Stacks, Definition 35.4.15, Tag 08WY; Mathlib's
  `IsStackFor` for the presieve `{φ.op}`, by `isStackFor_ofArrows_iff`).
* `Mod^fin(R)` is the full subcategory of finitely generated projective `R`-modules, which are
  the dualizable objects of `Mod(R)`. Base change preserves it, so the 2-limit of
  `Mod^fin(B) ⇉ Mod^fin(B ⊗_A B) ⇛ Mod^fin(B ⊗_A B ⊗_A B)` is the full subcategory of descent
  data whose `B`-module is finitely generated projective. Effective descent for `Mod^fin(-)`
  means that the comparison functor restricts to an equivalence between these full
  subcategories; full faithfulness and essential surjectivity are written out below.
-/

namespace OMA.S_mo_256278

open CategoryTheory Opposite TensorProduct

universe u

/-- The pseudofunctor `Spec R ↦ Mod(R)` on affine schemes (the category `CommRingCatᵒᵖ`),
whose pullback along `Spec B → Spec A` is extension of scalars. -/
noncomputable abbrev modulePseudofunctor :
    Pseudofunctor (LocallyDiscrete (CommRingCat.{u}ᵒᵖ)ᵒᵖ) Cat.{u, u + 1} :=
  (unopUnop CommRingCat.{u}).toPseudofunctor.comp CommRingCat.moduleCatExtendScalarsPseudofunctor

/-- The category of `B`-modules with descent data relative to `φ : A ⟶ B`. -/
abbrev ModuleDescentData {A B : CommRingCat.{u}} (φ : A ⟶ B) :=
  modulePseudofunctor.DescentData (fun (_ : Unit) => φ.op)

/-- The comparison functor `M ↦ B ⊗_A M` with its canonical descent datum. -/
noncomputable abbrev toModuleDescentData {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    ModuleCat.{u} A ⥤ ModuleDescentData φ :=
  modulePseudofunctor.toDescentData (fun (_ : Unit) => φ.op)

/-- `φ : A ⟶ B` is pure (universally injective): `M → B ⊗_A M`, `m ↦ 1 ⊗ m`, is injective
for every `A`-module `M`. -/
def IsPure {A B : CommRingCat.{u}} (φ : A ⟶ B) : Prop :=
  letI := φ.hom.toAlgebra
  ∀ (M : Type u) [AddCommGroup M] [Module A M], Function.Injective (TensorProduct.mk A B M 1)

/-- A module is finitely generated and projective, equivalently dualizable. -/
def IsFiniteProjective {R : CommRingCat.{u}} (M : ModuleCat.{u} R) : Prop :=
  Module.Finite R M ∧ Module.Projective R M

/-- `φ` is of effective descent for the stack of modules. -/
def IsEffectiveDescentForModules {A B : CommRingCat.{u}} (φ : A ⟶ B) : Prop :=
  (toModuleDescentData φ).IsEquivalence

/-- `φ` is of effective descent for the stack of finitely generated projective modules:
the comparison functor is fully faithful on finitely generated projective `A`-modules, and
every descent datum whose `B`-module is finitely generated projective is isomorphic to the
image of a finitely generated projective `A`-module. -/
def IsEffectiveDescentForFiniteProjective {A B : CommRingCat.{u}} (φ : A ⟶ B) : Prop :=
  (∀ M N : ModuleCat.{u} A, IsFiniteProjective M → IsFiniteProjective N →
      Function.Bijective (fun g : M ⟶ N => (toModuleDescentData φ).map g)) ∧
  (∀ D : ModuleDescentData φ, IsFiniteProjective (R := B) (D.obj ()) →
      ∃ M : ModuleCat.{u} A, IsFiniteProjective M ∧
        Nonempty ((toModuleDescentData φ).obj M ≅ D))

theorem main :
    (∀ (A B : CommRingCat.{u}) (φ : A ⟶ B),
      IsPure φ → IsEffectiveDescentForFiniteProjective φ) ∧
    (∀ (A B : CommRingCat.{u}) (φ : A ⟶ B),
      IsEffectiveDescentForModules φ → IsEffectiveDescentForFiniteProjective φ) ∧
    (∃ (A B : CommRingCat.{u}) (φ : A ⟶ B),
      IsEffectiveDescentForFiniteProjective φ ∧ ¬ IsEffectiveDescentForModules φ) := by
  sorry

end OMA.S_mo_256278
