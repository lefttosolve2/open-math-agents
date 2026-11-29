import Mathlib

namespace OMA.S_mo_201935

/-- Divide out the common divisor of the legs, then test the fixed residue (2)
modulo the square of the primitive hypotenuse. -/
theorem main :
    ∀ a b c : ℕ, a ^ 2 + b ^ 2 = c ^ 2 →
      (IsSquare ((a * b : ℕ) : ZMod (c ^ 2)) ↔
        c = 0 ∨ IsSquare (2 : ZMod ((c / a.gcd b) ^ 2))) := by
  sorry

end OMA.S_mo_201935
