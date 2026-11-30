import Mathlib

/-!
# Rational points and polygonal number sequences

Source: https://arxiv.org/abs/2610.32930, Proposition 4.4
Authors: Sakshi Gupta, Anit Kuckian, Indranath Sengupta.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For even m ≥ 4, n(m) is the least j ≥ 2 with m ≤ 2^(j+1)+2.
Proposition 4.4 states that if m belongs to I_n, meaning n(m)=n,
and n ≥ 3, then n is the base-2 floor logarithm of m-4.
-/
namespace OMA.S_arxiv_2610_32930

def level (n m : ℕ) : Prop := 4 ≤ m ∧ Even m ∧
    IsLeast {j : ℕ | 2 ≤ j ∧ m ≤ 2^(j+1)+2} n

theorem main : ∀ n m : ℕ, 3 ≤ n → level n m → Nat.log 2 (m-4) = n := by
  sorry
end OMA.S_arxiv_2610_32930