import Mathlib

/-!
# OEIS A328010: The 5x + 1 sequence beginning at 17.

Source: https://oeis.org/A328010

OEIS: "Alex V. Kontorovich & Jeffrey C. Lagarias conjectured that there are very few periodic orbits. One of them is shown here."
-/

namespace OMA.S_oeis_a328010

/-- The 5x + 1 sequence starting at 17. -/
def a328010 : ℕ → ℕ
  | 0 => 17
  | n + 1 => if a328010 n % 2 = 0 then a328010 n / 2 else 5 * a328010 n + 1

/-- The orbit is periodic with period 10. -/
theorem main : ∀ n : ℕ, a328010 (n + 10) = a328010 n := by
  sorry

end OMA.S_oeis_a328010
