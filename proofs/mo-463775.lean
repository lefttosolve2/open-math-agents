import OMAStatements.S_mo_463775
open OMA.S_mo_463775
open scoped BigOperators
namespace OMAAux_S_mo_463775

theorem main_aux :
    (∀ (R : Type*) [Ring R] (r s t : R),
      let e := fun a : R => AddMonoidAlgebra.single a (1 : ℤ)
      (square (e r) (e s * e t) = square (e r) (e s) * square (e r) (e t)) ∧
      (square (e r * e s) (e t) = square (e r) (e t) * square (e s) (e t))) ∧
    (∃ x y z : AddMonoidAlgebra ℤ ℤ,
      square x (y * z) ≠ square x y * square x z)  := by
  constructor
  · intro R _ r s t e
    have sq : ∀ a b : R, OMA.S_mo_463775.square (e a) (e b) = e (a * b) := by
      intro a b
      unfold OMA.S_mo_463775.square
      have : (MonoidAlgebra.ofCoeff (e a).coeff * MonoidAlgebra.ofCoeff (e b).coeff : MonoidAlgebra ℤ R) =
          MonoidAlgebra.single (a * b) 1 := by
        show MonoidAlgebra.single a (1 : ℤ) * MonoidAlgebra.single b 1 = _
        rw [MonoidAlgebra.single_mul_single, mul_one]
      rw [this]
      rfl
    have mu : ∀ a b : R, e a * e b = e (a + b) := fun a b => by
      show AddMonoidAlgebra.single a (1 : ℤ) * AddMonoidAlgebra.single b 1 = _
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
    constructor
    · rw [mu, sq, sq, sq, mu, mul_add]
    · rw [mu, sq, sq, sq, mu, add_mul]
  · have sq : ∀ (a b : ℤ) (c d : ℤ), OMA.S_mo_463775.square (AddMonoidAlgebra.single a c) (AddMonoidAlgebra.single b d) =
        AddMonoidAlgebra.single (a * b) (c * d) := by
      intro a b c d
      unfold OMA.S_mo_463775.square
      have : (MonoidAlgebra.ofCoeff (AddMonoidAlgebra.single a c).coeff *
          MonoidAlgebra.ofCoeff (AddMonoidAlgebra.single b d).coeff : MonoidAlgebra ℤ ℤ) =
          MonoidAlgebra.single (a * b) (c * d) := by
        show MonoidAlgebra.single a c * MonoidAlgebra.single b d = _
        rw [MonoidAlgebra.single_mul_single]
      rw [this]
      rfl
    refine ⟨AddMonoidAlgebra.single 0 2, AddMonoidAlgebra.single 0 1, AddMonoidAlgebra.single 0 1, ?_⟩
    rw [AddMonoidAlgebra.single_mul_single, sq, sq, AddMonoidAlgebra.single_mul_single]
    intro h
    have := congrArg (fun p : AddMonoidAlgebra ℤ ℤ => p.coeff 0) h
    simp at this
end OMAAux_S_mo_463775

theorem OMA.solution : type_of% @OMA.S_mo_463775.main := by exact @OMAAux_S_mo_463775.main_aux
