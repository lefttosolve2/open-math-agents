import OMAStatements.S_mo_463775
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_463775

private lemma square_basis {R : Type*} [Ring R] (a b : R) (p q : ℤ) :
    square (AddMonoidAlgebra.single a p) (AddMonoidAlgebra.single b q) =
      AddMonoidAlgebra.single (a * b) (p * q) := by
  change AddMonoidAlgebra.ofCoeff
    ((MonoidAlgebra.single a p * MonoidAlgebra.single b q : MonoidAlgebra ℤ R).coeff) = _
  rw [MonoidAlgebra.single_mul_single]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_463775.main := by
  constructor
  · intro R _ r s t
    dsimp only
    simp only [AddMonoidAlgebra.single_mul_single, square_basis, one_mul, mul_add, add_mul,
      and_self]
  · refine ⟨AddMonoidAlgebra.single 0 2, AddMonoidAlgebra.single 0 1,
      AddMonoidAlgebra.single 0 1, ?_⟩
    intro h
    simp only [AddMonoidAlgebra.single_mul_single, square_basis, add_zero, mul_zero,
      mul_one] at h
    have bad := congrArg (fun x : AddMonoidAlgebra ℤ ℤ => x.coeff 0) h
    norm_num [AddMonoidAlgebra.coeff_single] at bad
