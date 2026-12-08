import Mathlib

/-!
# Eigenvalues of D*L for the Laplacian L of a strongly connected weighted digraph
Source: https://mathoverflow.net/questions/123473
The asker has a weighted directed Laplacian `L` (off-diagonal entries `≤ 0`, zero row sums, strongly
connected digraph) and a positive diagonal matrix `D`, and asks for a relation or bound between the
eigenvalues of `L` and of `D L`. Claim: every complex eigenvalue `μ` of `D L` lies in a Gershgorin
disc `|μ - d_k L_kk| ≤ d_k L_kk` (so it is `0` or has positive real part, like for `L`), and the
kernel of `D L` is exactly the constants (so `0` is a geometrically simple eigenvalue).
Gershgorin's theorem is used from Mathlib; the kernel statement is a maximum principle argument.
-/

namespace OMA.S_mo_123473

theorem main : ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
    (∀ i j, i ≠ j → L i j ≤ 0) → (∀ i, ∑ j, L i j = 0) →
    (∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ L a b ≠ 0) i j) →
    (∀ i, 0 < d i) →
    (∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 →
        ((Matrix.diagonal d * L).map (algebraMap ℝ ℂ)).mulVec v = μ • v →
        (μ = 0 ∨ 0 < μ.re) ∧ ∃ k, ‖μ - (↑(d k * L k k) : ℂ)‖ ≤ d k * L k k) ∧
    (∀ v : Fin n → ℂ, ((Matrix.diagonal d * L).map (algebraMap ℝ ℂ)).mulVec v = 0 →
        ∃ c : ℂ, ∀ i, v i = c) := by
  sorry

end OMA.S_mo_123473
