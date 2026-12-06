import OMAStatements.S_mo_150708
import Mathlib

/-!
Part 1: the derivative of w^4 is 4 w^3, whose derivative is 12 w^2. Part 2: the determinant of a
diagonal matrix is the product of its entries; expand the product over Fin 4 and use ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_150708.main := by
  refine ⟨fun z => ?_, fun x => ?_⟩
  · have h1 : deriv (fun w : ℂ => w ^ 4) = fun w => 4 * w ^ 3 := by
      funext w
      rw [deriv_pow_field]
      norm_num
    rw [h1, deriv_const_mul_field, deriv_pow_field]
    have h3 : (3 : ℕ) - 1 = 2 := rfl
    rw [h3]
    push_cast
    ring
  · rw [Matrix.det_diagonal, Fin.prod_univ_four, Fin.prod_univ_four]
    ring
