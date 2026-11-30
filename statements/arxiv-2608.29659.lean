import Mathlib

/-!
# On the Babylonian division of trapezoids

Source: https://arxiv.org/abs/2608.29659, Proposition 5
Author: Franz Lemmermeyer.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For natural numbers m and n, the three expressions m²-n², 2mn, and m²+n²
satisfy the Pythagorean equation. Subtraction is in ℤ so the formula applies
also when m < n, as in the proposition's unrestricted quantification.
-/
namespace OMA.S_arxiv_2608_29659

theorem main : ∀ m n : ℕ,
    ((m : ℤ)^2 - (n : ℤ)^2)^2 + (2*(m : ℤ)*(n : ℤ))^2 =
      ((m : ℤ)^2 + (n : ℤ)^2)^2 := by
  sorry
end OMA.S_arxiv_2608_29659