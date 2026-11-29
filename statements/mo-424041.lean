import Mathlib

/-!
A sufficient test uses the rank and the row sums of the Gram matrix.
Both are finite calculations on M. The rows of A are the given vectors.
Source: https://mathoverflow.net/q/424041
-/

namespace OMA.S_mo_424041

theorem main : ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin k) ℝ),
    (A * A.transpose).rank = k → (A * A.transpose).mulVec (fun _ => 1) = 0 →
    ∀ x : Fin k → ℝ, (∀ i, 0 ≤ A.mulVec x i) → x = 0 := by sorry

end OMA.S_mo_424041
