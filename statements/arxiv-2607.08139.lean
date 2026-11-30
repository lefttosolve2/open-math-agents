import Mathlib

/-!
# Invertibility of anticommutator and commutators of n-potent elements

Source: https://arxiv.org/abs/2607.08139, Lemma 2.8
Authors: Vivek Bhabani Lama and Suhas B. N.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For n ≥ 2, if xⁿ=x and x,x²,...,xⁿ⁻¹ are pairwise distinct, then for
positive m the equality xᵐ=x holds exactly when m is 1 modulo n−1. This
is stated for arbitrary monoids, since the proof only uses multiplication.
-/
namespace OMA.S_arxiv_2607_08139

theorem main : ∀ (S : Type) [Monoid S] (x : S) (n m : ℕ),
    2 ≤ n → 1 ≤ m → x^n=x →
    (∀ i j, 1 ≤ i → i < n → 1 ≤ j → j < n → x^i=x^j → i=j) →
    (x^m=x ↔ (m-1) % (n-1)=0) := by
  sorry
end OMA.S_arxiv_2607_08139