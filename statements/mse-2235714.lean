import Mathlib

/-!
# If λ is an eigenvalue of B, then λ⁴ is an eigenvalue of B⁴

The question: if `λ` is an eigenvalue of the matrix `B`, prove that `λ⁴` is an eigenvalue of `B⁴`. Formalized for real `n × n` matrices, with eigenvalue meaning a nonzero `v` with `Bv = λv`. Induction gives `Bᵏv = λᵏv`; the same `v` works for `B⁴`.

Source: https://math.stackexchange.com/questions/2235714
-/

namespace OMA.S_mse_2235714

theorem main : ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (l : ℝ) (v : Fin n → ℝ), v ≠ 0 → B.mulVec v = l • v → ∃ w : Fin n → ℝ, w ≠ 0 ∧ (B ^ 4).mulVec w = l ^ 4 • w := by
  sorry

end OMA.S_mse_2235714
