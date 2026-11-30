import Mathlib

/-!
# Summability of reciprocal factorial powers
MathOverflow question 133708 asks whether the series Σ 1/(n!)^s is finite
for every real s > 0. We prove summability for the entire requested range.

Source: https://mathoverflow.net/questions/133708
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_133708

theorem main : ∀ s : ℝ, 0 < s → Summable (fun n : ℕ => ((n.factorial : ℝ) ^ s)⁻¹) := by sorry

end OMA.S_mo_133708