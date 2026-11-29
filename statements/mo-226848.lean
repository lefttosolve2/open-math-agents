import Mathlib

namespace OMA.S_mo_226848

/-- For fixed nonzero y and z, every admissible nonzero x is obtained by
subtracting y+z from a signed divisor of the displayed constant. This gives
an exact divisibility criterion, and implies the stated coprimality. -/
theorem main :
    ∀ (y z : ℤ), y ≠ 0 → z ≠ 0 →
      {x : ℤ | x ≠ 0 ∧ (x + y + z) ∣ (1 - x * y * z)} =
        (fun d : ℤ => d - y - z) '' {d | d ∣ 1 + y * z * (y + z) ∧ d ≠ y + z} ∧
      ∀ x : ℤ, (x + y + z) ∣ (1 - x * y * z) → IsCoprime (x + y) z := by
  sorry

end OMA.S_mo_226848
