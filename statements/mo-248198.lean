import Mathlib

/-!
# Ky Fan maximum principle: maximising tr(V^T A V) over orthonormal frames

Source: https://mathoverflow.net/questions/248198
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question asks for a proof of the proposition: for a real symmetric matrix `A` with
eigenvalues `λ₁ ≥ λ₂ ≥ ⋯ ≥ λₙ`,
`max { tr(Vᵀ A V) | V ∈ ℝ^{n×k}, VᵀV = Id_k } = ∑_{i=1}^k λ_i`
(the question's right-hand side is typed as `∑ λ_k`; the intended sum is over `λ_i`, `i ≤ k`).

`main` formalises exactly this: for every `n`, every `k ≤ n` and every real symmetric
(Hermitian) `A`, the sum of the `k` largest eigenvalues (Mathlib's `eigenvalues₀`, which is the
list of eigenvalues with multiplicity sorted in decreasing order) is the greatest element of the
set of values `tr(Vᵀ A V)` over `n × k` real matrices `V` with `Vᵀ V = 1`.
Convention: `k ≤ n` is needed for such `V` to exist; the sum over `i.val < k` is the sum of the
first `k` sorted eigenvalues.
-/

namespace OMA.S_mo_248198

theorem main : ∀ (n k : ℕ), k ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
    IsGreatest {t : ℝ | ∃ V : Matrix (Fin n) (Fin k) ℝ, V.transpose * V = 1 ∧ t = (V.transpose * A * V).trace}
      (∑ i : Fin (Fintype.card (Fin n)) with i.val < k, hA.eigenvalues₀ i) := by sorry

end OMA.S_mo_248198
