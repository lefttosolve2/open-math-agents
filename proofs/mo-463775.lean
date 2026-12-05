import OMAStatements.S_mo_463775
import Mathlib

open OMA.S_mo_463775

private lemma sq_single {R : Type*} [Ring R] (a b : R) (m n : ℤ) :
    square (AddMonoidAlgebra.single a m) (AddMonoidAlgebra.single b n) =
      AddMonoidAlgebra.single (a * b) (m * n) := by
  unfold square
  simp only [AddMonoidAlgebra.coeff_single, MonoidAlgebra.ofCoeff_single,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, AddMonoidAlgebra.ofCoeff_single]

theorem OMA.solution : type_of% @OMA.S_mo_463775.main := by
  refine ⟨?_, ?_⟩
  · intro R _ r s t e
    constructor
    · simp only [e, AddMonoidAlgebra.single_mul_single, sq_single, mul_add, one_mul]
    · simp only [e, AddMonoidAlgebra.single_mul_single, sq_single, add_mul, one_mul]
  · refine ⟨AddMonoidAlgebra.single 1 2, AddMonoidAlgebra.single 0 1, AddMonoidAlgebra.single 0 1, ?_⟩
    intro h
    simp only [AddMonoidAlgebra.single_mul_single, sq_single] at h
    have := congrArg (fun p => p.coeff 0) h
    simp [AddMonoidAlgebra.coeff_single] at this
