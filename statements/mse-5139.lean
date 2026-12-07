import Mathlib

/-!
# ⌊(8n + 13)/25⌋ − ⌊(n − 12 − ⌊(n − 17)/25⌋)/3⌋ is independent of n

The question (Apostol, analytic number theory): prove that `⌊(8n + 13)/25⌋ − ⌊(n − 12 − ⌊(n − 17)/25⌋)/3⌋` is independent of `n`. Here `n` ranges over the integers, and the constant value `4` is part of the conclusion. Each floor of an integer over a positive integer is integer division, and the resulting identity holds on every residue of `n` modulo `75`.

Source: https://math.stackexchange.com/questions/5139
-/

namespace OMA.S_mse_5139

theorem main : ∀ n : ℤ, ⌊(8 * (n : ℝ) + 13) / 25⌋ - ⌊((n : ℝ) - 12 - (⌊((n : ℝ) - 17) / 25⌋ : ℝ)) / 3⌋ = 4 := by
  sorry

end OMA.S_mse_5139
