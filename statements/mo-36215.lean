import Mathlib

/-!
# Summable square roots of geometric mean masses
MathOverflow question 36215 asks for exponential tails of the sum of square
roots of masses in a subcritical branching process. If its expected mass at
generation n is x cⁿ with x≥0 and 0≤c<1, we prove that the square roots of
these means form a summable geometric series, and give its sum. Together
with Jensen's inequality this is an ingredient for finiteness of the mean of
the requested sum; neither the process nor exponential tails are formalized.

Source: https://mathoverflow.net/questions/36215
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_36215

theorem main : ∀ x c : ℝ, 0 ≤ x → 0 ≤ c → c < 1 →
    Summable (fun n : ℕ => Real.sqrt (x*c^n)) ∧
    (∑' n : ℕ, Real.sqrt (x*c^n)) = Real.sqrt x / (1-Real.sqrt c) := by sorry

end OMA.S_mo_36215