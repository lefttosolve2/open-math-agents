import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Rowwise injectivity and diagonal homology of bisimplicial sets

https://mathoverflow.net/questions/301915

The injectivity assertion asks whether a map of bisimplicial sets inducing
injective maps on integral homology in every horizontal row and every degree
also induces injective maps on integral homology of the diagonal.
-/

open CategoryTheory Opposite Simplicial

namespace OMA.S_mo_301915

abbrev BisimplicialSet := SimplexCategoryᵒᵖ ⥤ SSet.{0}

def diagonal : BisimplicialSet ⥤ SSet.{0} :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ)

abbrev integralCoefficients := ModuleCat.of ℤ ℤ

theorem main : ∀ (X Y : BisimplicialSet) (f : X ⟶ Y),
    (∀ n k : ℕ, Mono (SSet.homologyMap (f.app (op ⦋n⦌)) integralCoefficients k)) →
    ∀ k : ℕ, Mono (SSet.homologyMap (diagonal.map f) integralCoefficients k) := by
  sorry

end OMA.S_mo_301915
