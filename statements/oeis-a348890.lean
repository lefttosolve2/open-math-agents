import Mathlib

/-!
# A quartic representation and its exceptional residue

Source: https://oeis.org/A348890
Credit: @stoyanov-x

The source counts representations
`n = 5 * w^4 + x^4 + y^2 + z^2` with nonnegative integers and `y <= z`.
It proves that no representation exists when `n = 12 (mod 16)` and conjectures
that this is the only congruence class with no representation.

The theorem below states the resulting equivalence.
-/

namespace OMA.S_oeis_a348890

/-- `n` has a representation by `5*w^4 + x^4 + y^2 + z^2`, with `y <= z`. -/
def Representable (n : ℕ) : Prop :=
  ∃ w x y z : ℕ,
    n = 5 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 ∧ y ≤ z

/-- **OEIS A348890 conjecture.** Exactly the integers congruent to twelve
modulo sixteen have no such representation. -/
theorem main :
    ∀ n : ℕ, ¬ Representable n ↔ n % 16 = 12 := by
  sorry

end OMA.S_oeis_a348890
