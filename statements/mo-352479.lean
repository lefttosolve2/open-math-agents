import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive definite kernels on categories

Source: https://mathoverflow.net/questions/352479 (Eric, 2020).
Credit: @nickpon

The question asks for a real kernel on the objects of a category whose matrix on every
finite subset is positive definite. An embedding of `Fin n` enumerates such a subset
without repetitions. The author asks in a comment for a construction using the morphisms
and leaves the choice of construction open. We exhibit one by prescribing larger values
for identical objects and for distinct isomorphic objects than for nonisomorphic objects.
These three numerical values specify the construction proposed here.
-/

namespace OMA.S_mo_352479

open CategoryTheory

universe v u

theorem main : ∀ (C : Type u) [Category.{v} C],
    ∃ K : C → C → ℝ,
      (∀ (n : ℕ) (a : Fin n ↪ C), (Matrix.of fun i j => K (a i) (a j)).PosDef) ∧
      (∀ A, K A A = 2) ∧
      (∀ A B, A ≠ B → IsIsomorphic A B → K A B = 1) ∧
      (∀ A B, ¬ IsIsomorphic A B → K A B = 0) := by
  sorry

end OMA.S_mo_352479
