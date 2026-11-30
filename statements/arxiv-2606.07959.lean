import Mathlib

/-!
# On the sequence gcd(aⁿ - 1, bⁿ - 1)

Source: https://arxiv.org/abs/2606.07959, Lemma 2.1, gcd identity
Author: Khai-Hoan Nguyen-Dang.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The second assertion of Lemma 2.1 is the gcd formula for powers minus one,
for x ≥ 2 and positive m and n. The preceding common-base assertion is not
included; subtraction here is natural-number subtraction as in the paper.
-/
namespace OMA.S_arxiv_2606_07959

theorem main : ∀ x m n : ℕ, 2 ≤ x → 1 ≤ m → 1 ≤ n →
    Nat.gcd (x^m-1) (x^n-1) = x^(Nat.gcd m n)-1 := by
  sorry
end OMA.S_arxiv_2606_07959