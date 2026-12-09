import Mathlib

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace OMA.S_mo_336297

universe w

/-- An open cover of a topological space `X`, given by a set of open subsets whose supremum is
the whole space `⊤`. -/
abbrev OpenCover (X : Type) [TopologicalSpace X] : Type :=
  { S : Set (Opens X) // sSup S = ⊤ }

/-- The formal-coproduct morphism associated to a refinement `τ : V → U` of open covers. -/
def refinementFP {X : Type} [TopologicalSpace X] {U V : OpenCover X}
    (τ : V.1 → U.1) (hτ : ∀ v : V.1, v.1 ≤ (τ v).1) :
    FormalCoproduct.mk (V.1) (Subtype.val : V.1 → Opens X) ⟶
      FormalCoproduct.mk (U.1) (Subtype.val : U.1 → Opens X) where
  f := τ
  φ v := homOfLE (hτ v)

/-- The Čech cohomology group `Ȟ^n(U, P)` of a presheaf `P` of abelian groups with respect to
an open cover `U`. -/
noncomputable abbrev cechCoverH {X : Type} [TopologicalSpace X]
    (U : OpenCover X) (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) : AddCommGrpCat.{w} :=
  ((cechComplexFunctor (A := AddCommGrpCat.{w}) (Subtype.val : U.1 → Opens X)).obj P).homology n

/-- The refinement homomorphism `Ȟ^n(U, P) ⟶ Ȟ^n(V, P)` induced by a refinement map
`τ : V → U` with `v ≤ τ v`. -/
noncomputable def cechRefinementHom {X : Type} [TopologicalSpace X]
    {U V : OpenCover X} (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{w})
    (τ : V.1 → U.1) (hτ : ∀ v : V.1, v.1 ≤ (τ v).1) (n : ℕ) :
    cechCoverH U P n ⟶ cechCoverH V P n :=
  HomologicalComplex.homologyMap
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{w}).map
      (Functor.whiskerRight
        (FormalCoproduct.cechFunctor.map (refinementFP τ hτ)).rightOp
        ((FormalCoproduct.evalOp.{0} (Opens X) AddCommGrpCat.{w}).obj P)))
    n

/-- The subgroup of refinement relations in the direct sum of Čech cohomology groups over all
open covers of `X`. -/
noncomputable def cechRelSubgroup (X : Type) [TopologicalSpace X]
    (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    AddSubgroup (DirectSum (OpenCover X) (fun U => (cechCoverH U P n : Type w))) :=
  AddSubgroup.closure
    { z | ∃ (U V : OpenCover X) (τ : V.1 → U.1) (hτ : ∀ v : V.1, v.1 ≤ (τ v).1)
            (x : (cechCoverH U P n : Type w)),
        z = DirectSum.of (fun U : OpenCover X => (cechCoverH U P n : Type w)) U x -
            DirectSum.of (fun U : OpenCover X => (cechCoverH U P n : Type w)) V
              ((cechRefinementHom P τ hτ n).hom x) }

/-- The Čech cohomology group `Ȟ^n(X, P) = colim_U Ȟ^n(U, P)` of a presheaf `P` of abelian
groups on a topological space `X`. -/
noncomputable abbrev cechCohomology (X : Type) [TopologicalSpace X]
    (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) : Type w :=
  DirectSum (OpenCover X) (fun U => (cechCoverH U P n : Type w)) ⧸ cechRelSubgroup X P n

/-- Does the short exact sequence
`0 → Ȟ²(X, F) → H²(X, F) → Ȟ¹(X, ℋ¹(F)) → 0`
from Grothendieck's Tohoku Example 3.8.3 exist for every topological space `X` and every sheaf
`F` of abelian groups on `X`? -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X]
      (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}),
      letI : HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
        HasExt.standard _
      ∃ (f : cechCohomology X F.obj 2 →+ F.H 2)
        (g : F.H 2 →+ cechCohomology X (F.cohomologyPresheaf 1) 1),
        Function.Injective f ∧ Function.Surjective g ∧
        ∀ y : F.H 2, g y = 0 ↔ ∃ x : cechCohomology X F.obj 2, f x = y := by sorry

end OMA.S_mo_336297
