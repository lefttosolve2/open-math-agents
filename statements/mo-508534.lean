import Mathlib

/-!
# Associativity of the Baer sum

Source: https://mathoverflow.net/questions/508534
Credit: @marcusbuffett
-/

namespace OMA.S_mo_508534

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u

/-- The external direct sum via the two projections and two inclusions. -/
noncomputable def extDirectSum {R : Type u} [Ring R]
    {M N : ModuleCat.{u} Rᵐᵒᵖ} (x y : Ext M N 1) :
    Ext (M ⊞ M) (N ⊞ N) 1 :=
  Ext.biprodAddEquiv.symm
    (x.comp (Ext.mk₀ biprod.inl) (add_zero 1),
     y.comp (Ext.mk₀ biprod.inr) (add_zero 1))

/-- Pull the external direct sum back along the diagonal and push it out along addition. -/
noncomputable def baerSum {R : Type u} [Ring R]
    {M N : ModuleCat.{u} Rᵐᵒᵖ} (x y : Ext M N 1) : Ext M N 1 :=
  ((Ext.mk₀ (biprod.lift (𝟙 M) (𝟙 M))).comp (extDirectSum x y) (zero_add 1)).comp
    (Ext.mk₀ (biprod.desc (𝟙 N) (𝟙 N))) (add_zero 1)

/-- Associativity for the pullback-pushout operation on extensions of right modules. -/
theorem main : ∀ {R : Type u} [Ring R] {M N : ModuleCat.{u} Rᵐᵒᵖ} (x y z : Ext M N 1),
    baerSum (baerSum x y) z = baerSum x (baerSum y z) := by
  sorry

end OMA.S_mo_508534
