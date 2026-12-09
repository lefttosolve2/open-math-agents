import Mathlib

/-!
# If A + AB − 2B = 0, then 2 is not an eigenvalue of A

The question: `A, B` are square matrices with `A + AB − 2B = 0`; prove `2` is not an eigenvalue of `A`. Real `n × n` matrices; "2 is not an eigenvalue" is written as: `Av = 2v` forces `v = 0`. `(A − 2I)(I + B) = A + AB − 2B − 2I = −2I`, so `A − 2I` has the two-sided inverse `−(I + B)/2`, and `(A − 2I)v = 0` gives `v = 0`.

Source: https://math.stackexchange.com/questions/4778162
-/

namespace OMA.S_mse_4778162

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A + A * B - (2 : ℝ) • B = 0 → ∀ v : Fin n → ℝ, A.mulVec v = (2 : ℝ) • v → v = 0 := by
  sorry

end OMA.S_mse_4778162
