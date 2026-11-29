import Mathlib

namespace OMA.S_oeis_a135096



/-- Sand's prime plus floored power conjecture. The published decimal
prefixes specify the enclosures below for the endpoints L and U. -/
theorem main :
    ∃ L U : ℝ, (57812 / 100000 ≤ L ∧ L < 57813 / 100000) ∧
      (136521 / 100000 ≤ U ∧ U < 136522 / 100000) ∧
      ∀ c : ℝ, L ≤ c → c ≤ U → ∀ n : ℕ, 2 < n →
        ∃ m p : ℕ, p.Prime ∧ (n : ℤ) = ⌊(m : ℝ) ^ c⌋ + (p : ℤ) := by
  sorry

end OMA.S_oeis_a135096
