import Mathlib

/-!
# Removing a simplicial subset from a simplicial set

Source: https://mathoverflow.net/questions/127561
Credit: @billylubanski

The requested model realizes the homotopy type of the topological complement.
The author's comment asks for finite output for finite input. As usual a finite
simplicial set has finitely many nondegenerate simplices in total. The post also
mentions a degreewise finite example with a group action and describes
functoriality as desirable without specifying a source category.
-/

open CategoryTheory

namespace OMA.S_mo_127561

universe u

theorem main : ∀ (A X : SSet.{u}) (i : A ⟶ X) [Mono i],
    ∃ Y : SSet.{u}, (X.Finite → Y.Finite) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (SSet.toTop.obj Y)
        {x : SSet.toTop.obj X // x ∉ Set.range (fun a : SSet.toTop.obj A => SSet.toTop.map i a)}) := by
  sorry

end OMA.S_mo_127561
