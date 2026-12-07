import Mathlib

/-!
# A − I is invertible for a real skew-symmetric A

The question: for a real skew-symmetric matrix `A` (`Aᵀ = −A`), show `A − I` is invertible. If `(A − I)v = 0` then `Av = v`; but `v·Av = (Aᵀv)·v = −(Av)·v = −v·Av`, so `v·Av = 0`, giving `v·v = 0` and `v = 0`.

Source: https://math.stackexchange.com/questions/2110877
-/

namespace OMA.S_mse_2110877

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A → IsUnit (A - 1) := by
  sorry

end OMA.S_mse_2110877
