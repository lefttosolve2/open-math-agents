import Mathlib

/-!
# For orthogonal A, B of odd size, A + B or A − B is singular

The question: `A` and `B` are real orthogonal `n × n` matrices with `n` odd; prove that at least one of `A + B` and `A − B` is singular. `A + B = A(A + B)ᵀB` and `A − B = −A(A − B)ᵀB`, so with `s = det A · det B = ±1`: `det(A + B) = s·det(A + B)` and `det(A − B) = −s·det(A − B)` (`n` odd). Whichever sign `s` has kills one of them.

Source: https://math.stackexchange.com/questions/1805790
-/

namespace OMA.S_mse_1805790

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), Odd n → A.transpose * A = 1 → B.transpose * B = 1 → (A + B).det = 0 ∨ (A - B).det = 0 := by
  sorry

end OMA.S_mse_1805790
