import Mathlib

/-!
# Is CosimplicialAlgebras left proper?

Source: https://mathoverflow.net/questions/36802
Credit: @bufoproover

Is the model category of cosimplicial commutative k-algebras, with
fibrations the degreewise surjections, left proper?

The base k is a unital commutative ring, possibly the zero ring. The
algebras and their maps are unital, and the base ring and algebra carriers
lie in the same arbitrary universe. A cosimplicial object is a covariant
functor from the simplex category of finite ordinals [n] = {0, ..., n},
for n ≥ 0, and order-preserving maps. A fibration is surjective in every
degree, including degree zero.

A weak equivalence induces isomorphisms in every degree on the
cohomology of the normalized cochains of the underlying cosimplicial
k-modules. The code uses the alternating coface complex, whose degree n
differential is the sum of the cofaces indexed by 0 through n + 1 with
signs (-1)^i. The natural comparison with normalized cochains is a
quasi-isomorphism (Stacks Project, Lemma 14.25.1, Tag 019I). A cofibration
has the left lifting property against all maps that are both fibrations
and weak equivalences.

Left properness fails for every nonzero k: there is a pushout square
in which the pushout of a weak equivalence along a cofibration is not a
weak equivalence. For the zero ring there is no such square, since all
unital algebras over it are trivial.
-/

namespace OMA.S_mo_36802

open CategoryTheory

abbrev CosimplicialAlgebras.{u} (k : Type u) [CommRing k] :=
  CosimplicialObject (CommAlgCat.{u} k)

noncomputable def cochains.{u} (k : Type u) [CommRing k] :
    CosimplicialAlgebras k ⥤ CochainComplex (ModuleCat.{u} k) ℕ :=
  ((Functor.whiskeringRight SimplexCategory (CommAlgCat.{u} k) (ModuleCat.{u} k)).obj
    (forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
      forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))) ⋙
    AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u} k)

variable (k : Type*) [CommRing k]

def weakEquivalence : MorphismProperty (CosimplicialAlgebras k) :=
  fun _ _ f => HomologicalComplex.quasiIso _ _ ((cochains k).map f)

def fibration : MorphismProperty (CosimplicialAlgebras k) :=
  fun _ _ f => ∀ n : SimplexCategory, Function.Surjective ((forget _).map (f.app n))

def cofibration : MorphismProperty (CosimplicialAlgebras k) :=
  (fibration k ⊓ weakEquivalence k).llp

theorem main :
    (∃ (A B C D : CosimplicialAlgebras k)
      (w : A ⟶ B) (i : A ⟶ C) (j : B ⟶ D) (w' : C ⟶ D),
      IsPushout w i j w' ∧ weakEquivalence k w ∧ cofibration k i ∧
        ¬ weakEquivalence k w') ↔ Nontrivial k := by
  sorry

end OMA.S_mo_36802
