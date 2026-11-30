import Mathlib

/-!
# Finding four vertices of a square of area n in a grid

Source: https://arxiv.org/abs/2611.24315, Lemma 3.3
Authors: Dohyeok Kim and Yunsoo Jang.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

Every positive integer that is odd or divisible by 4 is a difference of squares
of nonnegative integers. The subtraction is interpreted in ℤ.
-/
namespace OMA.S_arxiv_2611_24315

theorem main : ∀ n : ℕ, 0 < n → (Odd n ∨ 4 ∣ n) →
    ∃ x y : ℕ, (n : ℤ) = (x : ℤ)^2 - (y : ℤ)^2 := by
  sorry
end OMA.S_arxiv_2611_24315