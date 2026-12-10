import Mathlib

namespace OMA.S_mo_396326

/-!
MathOverflow 396326: Proof that block matrix has determinant 1
https://mathoverflow.net/questions/396326

For any real `n × m` matrix `A`, if `P` and `Q` are symmetric positive-definite matrices
satisfying `P^2 = I_n + A Aᵀ` and `Q^2 = I_m + Aᵀ A` (i.e., `P = √(I_n + A Aᵀ)` and
`Q = √(I_m + Aᵀ A)`), then the block matrix
```
  [ P   A ]
  [ Aᵀ  Q ]
```
has determinant `1`.
-/

theorem main :
    ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ)
      (P : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ),
      P.PosDef → Q.PosDef →
      P * P = 1 + A * A.transpose →
      Q * Q = 1 + A.transpose * A →
      (Matrix.fromBlocks P A A.transpose Q).det = 1 := by
  sorry

end OMA.S_mo_396326
