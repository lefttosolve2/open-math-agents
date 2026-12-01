import Mathlib

/-!
# A Korselt characterization using Lucas-balancing numbers

Source: https://arxiv.org/abs/2611.02054, Lemma 2
Author: Hayat Bensella.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For the Lucas-balancing sequence C₀ = 1, C₁ = 3, Cₙ₊₂ = 6Cₙ₊₁ - Cₙ,
consecutive terms are coprime and CₙCₙ₊₂ - Cₙ₊₁² = 8 for every n ≥ 0.
-/
namespace OMA.S_arxiv_2611_02054

def lucasBal : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | n+2 => 6 * lucasBal (n+1) - lucasBal n

theorem main : ∀ n : ℕ,
    Int.gcd (lucasBal n) (lucasBal (n+1)) = 1 ∧
    lucasBal n * lucasBal (n+2) - lucasBal (n+1)^2 = 8 := by
  sorry
end OMA.S_arxiv_2611_02054