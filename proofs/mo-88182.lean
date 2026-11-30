import OMAStatements.S_mo_88182
import Mathlib

-- Problem: MathOverflow 88182 (What is the dimension of a sheaf?)
-- Credit: @scott-cmd11

theorem OMA.solution : type_of% @OMA.S_mo_88182.main := by
  open CategoryTheory AlgebraicGeometry TensorProduct in
  open scoped TensorProduct Pointwise in
  intro X Y f x
  let A := X.presheaf.stalk x
  let B := Y.presheaf.stalk (f x)
  let : Algebra B A := (f.stalkMap x).hom.toAlgebra
  let D := KaehlerDifferential B A
  let K := CommRingCat.of ((A ⧸ IsLocalRing.maximalIdeal A))
  let V := ModuleCat.of K ((A ⧸ IsLocalRing.maximalIdeal A) ⊗[A] D)
  refine ⟨?_, ⟨TensorProduct.quotTensorEquivQuotSMul D (IsLocalRing.maximalIdeal A)⟩⟩
  exact (((tilde.toTildeΓNatIso (R := K)).app V).symm.toLinearEquiv).rank_eq
