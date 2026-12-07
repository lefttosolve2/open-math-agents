import Mathlib

/-!
# For 2 × 2 real A, B with B ≠ 0 and AB = −BA, tr A = 0 or det A = 0

The question: `A` and `B` are `2 × 2` real matrices with `B ≠ 0` and `AB = −BA`; show `tr(A) = 0` or `det(A) = 0`. Cayley–Hamilton gives `A² = tr(A)A − det(A)I`, and `A²B = BA²`, so `tr(A)(AB − BA) = 0`, i.e. `2tr(A)BA = 0`. If `tr(A) ≠ 0` then `BA = AB = 0`, and `det(A) ≠ 0` would force `B = 0`.

Source: https://math.stackexchange.com/questions/3805022
-/

namespace OMA.S_mse_3805022

theorem main : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, B ≠ 0 → A * B = -(B * A) → A.trace = 0 ∨ A.det = 0 := by
  sorry

end OMA.S_mse_3805022
