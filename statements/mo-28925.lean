import Mathlib

/-!
# Is `‖ |A| + |B| ‖_HS ≥ ‖A + B‖_HS`? (MathOverflow 28925)

Source: https://mathoverflow.net/questions/28925 (CC BY-SA 4.0)

Question. With `|C| = (C^* C)^{1/2}` and the Hilbert–Schmidt norm `‖C‖_HS = (tr C^* C)^{1/2}`, what is
the best constant `c` such that `‖ |A| + |B| ‖_HS ≥ c ‖A + B‖_HS` for all operators `A, B` on a
Hilbert space? The answer posted in the thread argues (via `|tr(A^* B)| ≤ tr(|A| |B|)`) that "you can
get away with `c = 1`", sharp for `A = B ≥ 0`, i.e. that the best constant is `1`. `main` states
that claimed answer: `‖A + B‖_HS ≤ ‖ |A| + |B| ‖_HS` for all `A, B`.

Formalization notes:
* Operators are taken on the finite-dimensional Hilbert spaces `ℂ^n` (complex `n × n` matrices),
  where every operator is Hilbert–Schmidt; these are among the operators the question quantifies
  over.
* `|A|` is described relationally: `P` is positive semidefinite with `P * P = Aᴴ * A`. The positive
  semidefinite square root of `Aᴴ * A` is unique, so `P = |A|`.
* Both sides are compared squared: `hs2 C = re (tr (Cᴴ * C)) = ‖C‖_HS ^ 2`, and both norms are
  nonnegative, so `hs2 (A + B) ≤ hs2 (|A| + |B|)` is equivalent to the inequality with `c = 1`.
-/

namespace OMA.S_mo_28925

open scoped Matrix ComplexOrder

/-- The squared Hilbert–Schmidt norm `re (tr (Cᴴ C))` of a complex square matrix. -/
noncomputable def hs2 {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) : ℝ := (Matrix.trace (Cᴴ * C)).re

theorem main : ∀ (n : ℕ) (A B P Q : Matrix (Fin n) (Fin n) ℂ),
    P.PosSemidef → P * P = Aᴴ * A → Q.PosSemidef → Q * Q = Bᴴ * B →
    hs2 (A + B) ≤ hs2 (P + Q) := by
  sorry

end OMA.S_mo_28925
