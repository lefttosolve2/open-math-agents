import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1
import Mathlib

/-!
# Step `oeis-a376338…H2.R4.H1.R1.H2.R1`: split the even exponent by its residue mod 4

`H2` of that reduction: for a prime `p ≡ 7 (mod 8)` and an **even** exponent `a ≥ 3`, the power `p^a` is not a
term of the sequence:

    ∀ p a, p.Prime → p % 8 = 7 → 3 ≤ a → Even a → ¬ IsTerm (p^a)

An even `a` is either `0` or `2` mod `4`, and the two classes behave differently for questions about whether
`p^a` has a special form: when `4 ∣ a`, `p^a` is a perfect fourth power, so any criterion sensitive to being a
square of a square applies directly; when `a ≡ 2 (mod 4)`, `p^a` is a square but **not** a fourth power, and that
route is unavailable.

* `H1` — `a ≡ 0 (mod 4)`;
* `H2` — `a ≡ 2 (mod 4)`.

Both classes are inhabited above the threshold (`a = 4`, `a = 6`) and they exhaust the even `a ≥ 3`, so the split
loses nothing. `main` supplies the case by `by_cases` on `a % 4 = 0`.
-/

-- Reduction oeis-a376338.R1.H2.R4.H1.R1.H2.R1 of step oeis-a376338.R1.H2.R4.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R1

open OMA.S_oeis_a376338

/-- The class `a ≡ 0 (mod 4)`: `p^a` is a fourth power. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 8 = 7 → 3 ≤ a → Even a → a % 4 = 0 → ¬ IsTerm (p ^ a)

/-- The class `a ≡ 2 (mod 4)`: `p^a` is a square but not a fourth power. -/
def H2 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 8 = 7 → 3 ≤ a → Even a → a % 4 ≠ 0 → ¬ IsTerm (p ^ a)

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H1_R1.H2 := by
  intro h1 h2 p a hp hmod ha hev
  by_cases h : a % 4 = 0
  · exact h1 p a hp hmod ha hev h
  · exact h2 p a hp hmod ha hev h

end OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R1
