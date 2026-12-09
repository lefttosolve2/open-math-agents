import Mathlib
open Matrix

theorem main {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (f : ℕ → Fin n → ℝ) (s : ℕ) (p : ℕ → Fin n → ℝ)
    (h0 : p 0 = f s) (hp : ∀ k, p (k+1) = A *ᵥ p k + B *ᵥ u (s+k)) (N : ℕ) :
    p N = (A^N) *ᵥ f s + ∑ k ∈ Finset.range N, (A^(N-1-k)) *ᵥ (B *ᵥ u (s+k)) := by
  sorry