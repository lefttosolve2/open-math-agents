import Mathlib

/-!
# Real symmetric matrices with equal power traces are orthogonally similar

Source: https://mathoverflow.net/questions/311551

The question starts from the classical test for two real symmetric `n × n` matrices `A`, `B`:
if `Tr(A^k) = Tr(B^k)` for `k = 1, ..., n`, then both can be rotated to the same diagonal
matrix of eigenvalues, so the set `{O : O Oᵀ = I, B = Oᵀ A O}` of orthogonal change of basis
matrices is not empty (the question then asks how to cut this set down further). We state that
starting fact: for real symmetric `A`, `B` with `Tr(A^k) = Tr(B^k)` for all `1 ≤ k ≤ n`, there
is a real matrix `O` with `O * Oᵀ = 1` and `B = Oᵀ * A * O`.
-/

namespace OMA.S_mo_311551

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A.IsSymm → B.IsSymm →
    (∀ k : ℕ, 1 ≤ k → k ≤ n → (A ^ k).trace = (B ^ k).trace) →
    ∃ O : Matrix (Fin n) (Fin n) ℝ, O * O.transpose = 1 ∧ B = O.transpose * A * O := by
  sorry

end OMA.S_mo_311551
