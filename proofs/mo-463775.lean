import OMAStatements.S_mo_463775

open OMA.S_mo_463775
namespace OMA.X_mo_463775

theorem square_single {R : Type*} [Ring R] (i j : R) (a b : ℤ) :
    square (AddMonoidAlgebra.single i a) (AddMonoidAlgebra.single j b) =
      AddMonoidAlgebra.single (i*j) (a*b) := by
  change AddMonoidAlgebra.ofCoeff
    ((MonoidAlgebra.single i a * MonoidAlgebra.single j b : MonoidAlgebra ℤ R).coeff) = _
  rw [MonoidAlgebra.single_mul_single]
  rfl
end OMA.X_mo_463775

open OMA.X_mo_463775

theorem OMA.solution : type_of% @OMA.S_mo_463775.main := by
  constructor
  · intro R _ r s t
    dsimp only
    simp only [AddMonoidAlgebra.single_mul_single, one_mul, square_single, mul_add, add_mul,
      and_self]
  · refine ⟨AddMonoidAlgebra.single 0 2, AddMonoidAlgebra.single 0 1,
      AddMonoidAlgebra.single 0 1, ?_⟩
    intro he
    have h := congrArg (fun a : AddMonoidAlgebra ℤ ℤ => a.coeff 0) he
    simp only [AddMonoidAlgebra.single_mul_single,square_single] at h
    norm_num [AddMonoidAlgebra.coeff_single] at h
