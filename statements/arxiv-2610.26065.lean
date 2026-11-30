import Mathlib

/-!
# Carmichael numbers constructed from consecutive Jacobsthal numbers

Source: https://arxiv.org/abs/2610.26065, Lemma 2
Author: Hayat Bensella.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The Jacobsthal numbers have J₀=0, J₁=1 and J_(n+2)=J_(n+1)+2J_n.
For k ≥ 1, J_k is coprime to both J_(k+1) and J_(k+2).
We write k=n+1 to express the positive-index condition.
-/
namespace OMA.S_arxiv_2610_26065

def jacob : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => jacob (n+1) + 2 * jacob n

theorem main : ∀ n : ℕ,
    Nat.Coprime (jacob (n+1)) (jacob (n+2)) ∧
      Nat.Coprime (jacob (n+1)) (jacob (n+3)) := by
  sorry
end OMA.S_arxiv_2610_26065