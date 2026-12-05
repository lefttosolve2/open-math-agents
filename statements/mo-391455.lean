import Mathlib

/-!
# Superfluous axioms for ribbon Hopf algebra

Source: https://mathoverflow.net/questions/391455 (Minkowski, 29 April 2021)
Credit: @sobrien032

> Claim 1: (1), (2) imply (4)
>
> Claim 2: (2), (3), (4) imply (1)
>
> Can anyone help with a proof/reference?

`main` states both implications for each central element of a quasitriangular Hopf algebra.

Conventions:
* The base is an arbitrary field, as in the usual textbook definition of a Hopf algebra.
  The algebra may be infinite-dimensional, and the field has arbitrary characteristic.
  The Hopf algebra operations are Mathlib's comultiplication, counit and antipode.
* The universal R-matrix is a unit of the tensor-square algebra. The three usual
  quasitriangular identities are encoded in `Quasitriangular`. The tensor flip is
  `Algebra.TensorProduct.comm`. In the triple tensor product, `leg12`, `leg13`
  and `leg23` send a pure tensor to the indicated positions and insert the unit
  in the empty position. The triple tensor product is associated to the left. The usual counit normalization
  of the R-matrix follows from the stated identities and invertibility.
* The Drinfeld element is the image of the R-matrix under the linear map
  sending `a ⊗ b` to `S(b) * a`. Multiplication in (2) takes place in the tensor
  square, with `(R₂₁ R₁₂)⁻¹` multiplying the entire tensor `v ⊗ v` on the left.
* Centrality is expressed by `Commute v a` for all elements `a` of the algebra.
  The two implications take exactly the indicated ribbon equations as premises.
* The request for a reference is omitted because the statement expresses the two
  mathematical implications.
-/

namespace OMA.S_mo_391455

open TensorProduct Coalgebra HopfAlgebra
open scoped TensorProduct

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- Insert the unit in the third position. -/
noncomputable def leg12 : (A ⊗[k] A) →ₗ[k] ((A ⊗[k] A) ⊗[k] A) :=
  (TensorProduct.mk k (A ⊗[k] A) A).flip 1

/-- Insert the unit in the second position. -/
noncomputable def leg13 : (A ⊗[k] A) →ₗ[k] ((A ⊗[k] A) ⊗[k] A) :=
  (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap.rTensor A

/-- Insert the unit in the first position. -/
noncomputable def leg23 : (A ⊗[k] A) →ₗ[k] ((A ⊗[k] A) ⊗[k] A) :=
  (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap.rTensor A

/-- A universal R-matrix on the given Hopf algebra. -/
structure Quasitriangular (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] where
  R : (A ⊗[k] A)ˣ
  intertwine : ∀ a : A,
    (R : A ⊗[k] A) * comul a = Algebra.TensorProduct.comm k A A (comul a) * (R : A ⊗[k] A)
  comul_left : (comul (R := k)).rTensor A (R : A ⊗[k] A) = leg13 ↑R * leg23 ↑R
  comul_right : (TensorProduct.assoc k A A A).symm ((comul (R := k)).lTensor A
    (R : A ⊗[k] A)) = leg13 ↑R * leg12 ↑R

/-- Drinfeld's element, obtained by applying the antipode to the second leg and
multiplying it by the first leg, in that order. -/
noncomputable def drinfeld (r : A ⊗[k] A) : A :=
  LinearMap.mul' k A ((antipode k).rTensor A (TensorProduct.comm k A A r))

/-- The unit with value `R₂₁ R₁₂`. -/
def monodromy (r : (A ⊗[k] A)ˣ) : (A ⊗[k] A)ˣ :=
  r.map (Algebra.TensorProduct.comm k A A).toMonoidHom * r

/-- The coproduct relation (2). -/
def coproductAxiom (r : (A ⊗[k] A)ˣ) (v : A) : Prop :=
  comul (R := k) v = (↑((monodromy r)⁻¹) : A ⊗[k] A) * (v ⊗ₜ[k] v)

/-- Both implications between the four ribbon axioms in the question. -/
theorem main : ∀ (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A]
    (q : Quasitriangular k A) (v : A), (∀ a : A, Commute v a) →
    let u := drinfeld (q.R : A ⊗[k] A)
    ((v ^ 2 = u * antipode k u) → coproductAxiom q.R v → antipode k v = v) ∧
    (coproductAxiom q.R v → counit (R := k) v = 1 → antipode k v = v →
      v ^ 2 = u * antipode k u) := by
  sorry

end OMA.S_mo_391455
