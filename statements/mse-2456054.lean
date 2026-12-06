import Mathlib

/-!
# For 2×2 matrices, det(P+Q+R) = det(P+Q) + det(Q+R) + det(R+P) − det P − det Q − det R

The question: for any three `2 × 2` matrices `P, Q, R`, prove `det(P+Q+R) = det(P+Q) + det(Q+R) + det(R+P) − det(P) − det(Q) − det(R)`. Stated over the reals. The `2 × 2` determinant is a quadratic form in the entries, so its polarization gives the identity.

Source: https://math.stackexchange.com/questions/2456054
-/

namespace OMA.S_mse_2456054

theorem main : ∀ P Q R : Matrix (Fin 2) (Fin 2) ℝ, (P + Q + R).det = (P + Q).det + (Q + R).det + (R + P).det - P.det - Q.det - R.det := by
  sorry

end OMA.S_mse_2456054
