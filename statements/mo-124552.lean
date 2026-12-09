import Mathlib

namespace OMA.S_mo_124552

/-!
MathOverflow 124552: Standard practice for large dense truncated SVD computations
https://mathoverflow.net/questions/124552

For an `m × n` real matrix `A` with singular value decomposition
`A = ∑ s : Fin r, σ s • Matrix.vecMulVec (u s) (v s)`, where `u : Fin r → Fin m → ℝ` and
`v : Fin r → Fin n → ℝ` are orthonormal families, let `A_k` be the rank-`k` truncated SVD
keeping only indices `s.val < k`.
We prove the exact Frobenius norm identities governing truncated SVD approximation:
1. Exact Frobenius norm (Parseval): `frobSq A = ∑ s : Fin r, (σ s) ^ 2`.
2. Exact rank-`k` truncation residual: `frobSq (A - A_k) = ∑ s ∈ Finset.univ.filter (fun s : Fin r => k ≤ s.val), (σ s) ^ 2`.
3. Pythagorean orthogonality: `frobSq A = frobSq A_k + frobSq (A - A_k)`.
-/

def frobSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

def svdSum {m n r : ℕ} (S : Finset (Fin r)) (σ : Fin r → ℝ)
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  ∑ s ∈ S, σ s • Matrix.vecMulVec (u s) (v s)

theorem main {m n r : ℕ} (σ : Fin r → ℝ)
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ)
    (hu : ∀ a b : Fin r, dotProduct (u a) (u b) = if a = b then 1 else 0)
    (hv : ∀ a b : Fin r, dotProduct (v a) (v b) = if a = b then 1 else 0)
    (k : ℕ) :
    let A := svdSum Finset.univ σ u v
    let A_k := svdSum (Finset.univ.filter (fun s : Fin r => s.val < k)) σ u v
    frobSq A = ∑ s : Fin r, (σ s) ^ 2 ∧
    frobSq (A - A_k) = ∑ s ∈ Finset.univ.filter (fun s : Fin r => k ≤ s.val), (σ s) ^ 2 ∧
    frobSq A = frobSq A_k + frobSq (A - A_k) := by
  sorry

end OMA.S_mo_124552
