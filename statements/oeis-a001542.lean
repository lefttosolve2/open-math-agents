import Mathlib

namespace OMA.S_oeis_a001542

/-- A001542 consists of the numbers k for which 2*k^2 + 1 is a square.
The proposed characterization bounds the hypotenuse-to-perimeter
ratio of every strictly ordered Pythagorean triple. -/
theorem main : ∀ k : ℕ, (∃ s : ℕ, s ^ 2 = 2 * k ^ 2 + 1) ↔
    ∀ a b c : ℕ, a < b → b < c → a ^ 2 + b ^ 2 = c ^ 2 →
      c < k * (a + b + c) := by
  sorry

end OMA.S_oeis_a001542
