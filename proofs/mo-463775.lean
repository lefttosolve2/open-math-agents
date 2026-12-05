import OMAStatements.S_mo_463775
import Mathlib

namespace OMA.P463775
open OMA.S_mo_463775

lemma sq_single {R : Type*} [Ring R] (a b : R) (r s : ℤ) :
    square (AddMonoidAlgebra.single a r) (AddMonoidAlgebra.single b s) =
      AddMonoidAlgebra.single (a * b) (r * s) := by
  show AddMonoidAlgebra.ofCoeff ((MonoidAlgebra.single a r * MonoidAlgebra.single b s).coeff) = _
  rw [MonoidAlgebra.single_mul_single]
  rfl

theorem X :
    (∀ (R : Type*) [Ring R] (r s t : R),
      let e := fun a : R => AddMonoidAlgebra.single a (1 : ℤ)
      (square (e r) (e s * e t) = square (e r) (e s) * square (e r) (e t)) ∧
      (square (e r * e s) (e t) = square (e r) (e t) * square (e s) (e t))) ∧
    (∃ x y z : AddMonoidAlgebra ℤ ℤ,
      square x (y * z) ≠ square x y * square x z) := by
  refine ⟨fun R _ r s t => ?_, ?_⟩
  · simp only [AddMonoidAlgebra.single_mul_single, sq_single, mul_one, mul_add, add_mul]
    simp
  · refine ⟨AddMonoidAlgebra.single 1 2, AddMonoidAlgebra.single 0 1, AddMonoidAlgebra.single 0 1, ?_⟩
    rw [AddMonoidAlgebra.single_mul_single, sq_single, sq_single, AddMonoidAlgebra.single_mul_single]
    intro h
    have := congrArg (fun p : AddMonoidAlgebra ℤ ℤ => p.coeff 0) h
    simp at this

end OMA.P463775

theorem OMA.solution : type_of% @OMA.S_mo_463775.main := OMA.P463775.X
