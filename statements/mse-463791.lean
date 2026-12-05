import Mathlib

/-!
# ABᵀ, CDᵀ symmetric and ADᵀ − BCᵀ = I imply AᵀD − CᵀB = I

The question: let `A, B, C, D` be complex `n × n` matrices such that `ABᵀ` and `CDᵀ` are symmetric and `ADᵀ − BCᵀ = I`. Prove `AᵀD − CᵀB = I`. Here `ᵀ` is the plain transpose, as in the question. With the block matrices `M = [[A, B], [C, D]]` and `N = [[Dᵀ, −Bᵀ], [−Cᵀ, Aᵀ]]`, the hypotheses say `MN = I`; so `NM = I`, whose lower-right block is `−CᵀB + AᵀD = I`.

Source: https://math.stackexchange.com/questions/463791
-/

namespace OMA.S_mse_463791

theorem main : ∀ (n : ℕ) (A B C D : Matrix (Fin n) (Fin n) ℂ), (A * B.transpose).transpose = A * B.transpose → (C * D.transpose).transpose = C * D.transpose → A * D.transpose - B * C.transpose = 1 → A.transpose * D - C.transpose * B = 1 := by
  sorry

end OMA.S_mse_463791
