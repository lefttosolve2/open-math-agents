import Mathlib

/-!
# If Av = λv, then Aᵏv = λᵏv

The question: prove that an eigenvector `v` of `A` with eigenvalue `λ` is also an eigenvector of `A^k` for every positive integer `k`, and find the eigenvalue. Formalized for real `n × n` matrices: `A^k v = λ^k v` for every natural `k`, by induction on `k`.

Source: https://math.stackexchange.com/questions/572454
-/

namespace OMA.S_mse_572454

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (l : ℝ) (v : Fin n → ℝ) (k : ℕ), Matrix.mulVec A v = l • v → Matrix.mulVec (A ^ k) v = l ^ k • v := by
  sorry

end OMA.S_mse_572454
