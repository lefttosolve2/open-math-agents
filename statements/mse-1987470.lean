import Mathlib

/-!
# A one-sided zero divisor gives a two-sided zero divisor

The question takes a ring (not necessarily with unity) with a nonzero left zero divisor `a` (so `ab = 0` with `b ≠ 0`) and asks to show that the ring has a two-sided zero divisor.
Formalized here for a `NonUnitalRing`: there is `c ≠ 0` with `c d = 0` and `e c = 0` for some nonzero `d`, `e`.

Source: https://math.stackexchange.com/questions/1987470
-/

namespace OMA.S_mse_1987470

theorem main : ∀ (R : Type) [NonUnitalRing R] (a b : R), a ≠ 0 → b ≠ 0 → a * b = 0 → ∃ c : R, c ≠ 0 ∧ (∃ d : R, d ≠ 0 ∧ c * d = 0) ∧ (∃ e : R, e ≠ 0 ∧ e * c = 0) := by
  sorry

end OMA.S_mse_1987470
