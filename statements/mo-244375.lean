import Mathlib

/-!
# Galois categories are finitary extensive
Source: https://mathoverflow.net/questions/244375
The asker wonders whether a Galois category (a category with a fibre functor to finite sets
satisfying the usual axioms, in the sense of Lenstra / SGA1) is extensive, so that coproduct
decompositions (and connected components) behave functorially.
The claim below: every Galois category `C`, with a fibre functor `F`, is finitary extensive
(finite coproducts are disjoint and universal, indeed van Kampen).
-/

namespace OMA.S_mo_244375

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

universe u v w

theorem main : ∀ (C : Type u) [Category.{v} C] [PreGaloisCategory C]
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F], FinitaryExtensive C := by
  sorry

end OMA.S_mo_244375
