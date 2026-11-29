import Mathlib

/-!
Transposing a matrix or interchanging the factors of a product preserves
the middle characteristic coefficients, as does an invertible change of
basis. Inverting an invertible matrix reverses its characteristic
polynomial up to the determinant normalization, interchanging the middle
coefficients in reverse order.

Source: https://mathoverflow.net/questions/321210
-/

namespace OMA.S_mo_321210

open Matrix Polynomial

theorem main : ∀ (R : Type*) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R),
    A.transpose.charpoly = A.charpoly ∧ (A * B).charpoly = (B * A).charpoly ∧
    (∀ P : (Matrix (Fin n) (Fin n) R)ˣ,
      (P.val * A * P.inv).charpoly = A.charpoly) ∧
    (IsUnit A → A⁻¹.charpoly = (-1) ^ n * C (Ring.inverse A.det) * A.charpoly.reverse) := by sorry

end OMA.S_mo_321210
