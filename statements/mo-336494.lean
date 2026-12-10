import Mathlib

namespace OMA.S_mo_336494

/-- Young's Inequality for products: for `a, b ≥ 0` and Hölder conjugate exponents `p, q`,
`a * b ≤ a ^ p / p + b ^ q / q`. -/
theorem main :
    ∀ {a b p q : ℝ}, 0 ≤ a → 0 ≤ b → p.HolderConjugate q →
      a * b ≤ a ^ p / p + b ^ q / q := by
  sorry

end OMA.S_mo_336494
