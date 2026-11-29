import Mathlib

/-!
# The least positive solution of a linear congruence

Source: https://mathoverflow.net/questions/358583
Credit: @marcusbuffett
-/

namespace OMA.S_mo_358583

theorem main :
    ∀ (p : ℕ) (a b : ℤ), p.Prime → ¬ (p : ℤ) ∣ a * b →
      IsLeast {x : ℤ | 0 < x ∧ a * x ≡ b [ZMOD p]} ((b * a ^ (p - 2)) % p) := by sorry

end OMA.S_mo_358583
