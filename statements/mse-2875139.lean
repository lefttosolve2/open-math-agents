import Mathlib

/-!
# det A and det(A mod 2) have the same parity

The question: let `A` be an `n × n` matrix of natural numbers and let `B` be obtained from `A` by replacing each entry by its remainder mod `2`; prove that `det A` and `det B` have the same parity. The statement allows integer entries, which include the natural-number case. Reducing mod `2` is a ring map `ℤ → ℤ/2`, it commutes with the determinant, and `A` and `B` have the same image.

Source: https://math.stackexchange.com/questions/2875139
-/

namespace OMA.S_mse_2875139

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), (A.det - (A.map (fun x => x % 2)).det) % 2 = 0 := by
  sorry

end OMA.S_mse_2875139
