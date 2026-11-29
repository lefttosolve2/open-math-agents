import Mathlib

/-!
# A lower bound for the largest eigenvalue of `B Bᴴ` from row and column sums

Source: https://mathoverflow.net/questions/90740
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

Question: for a positive semidefinite Hermitian `A = B Bᴴ` with `B ∈ ℂ^(n×m)`, can one obtain a lower
bound for the largest eigenvalue of `A` of the form (2)
`max_j ∑_k |b_jk| + min_k ∑_j |b_jk| - 1 ≤ λ_max(A)`.
(Form (1), without absolute values, is not formalised here; it needs a hypothesis making the sums
real.) `main` states that bound (2) holds for every `n, m ≥ 1` and every complex matrix `B`;
`λ_max` is the largest eigenvalue of the Hermitian matrix `B * Bᴴ`.

The first answer gives the counterexample `B` with first row all `1/2` and other rows zero, for which
the left side is `(n-1)/2` and `λ_max = n/4`; so `main` is false.
-/

namespace OMA.S_mo_90740

theorem main : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ B : Matrix (Fin n) (Fin m) ℂ,
    (⨆ j : Fin n, ∑ k : Fin m, ‖B j k‖) + (⨅ k : Fin m, ∑ j : Fin n, ‖B j k‖) - 1 ≤
      ⨆ i : Fin n, (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues i := by sorry

end OMA.S_mo_90740
