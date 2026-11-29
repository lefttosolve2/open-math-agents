import Mathlib

/-!
Source: https://mathoverflow.net/questions/481268.
The threshold is positive, as in the author's convention for natural numbers.
Uniqueness is of the pair consisting of the translate and the square root.
-/

namespace OMA.S_mo_481268

theorem main : ∃ (A : Set ℤ) (f : A → ℕ), (∀ a, 0 < f a) ∧
    ∀ z : ℤ, ∃! p : A × ℕ, f p.1 ≤ p.2 ∧ z = p.1.val + (p.2 : ℤ)^2 := by sorry

end OMA.S_mo_481268
