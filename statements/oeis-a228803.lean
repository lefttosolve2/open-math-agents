import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Monotone.Basic

/-!
# A228803: Denominators of rational numbers having continued fraction consisting entirely of 1s and 2s.

Source: https://oeis.org/A228803
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a228803

/-- Evaluate a finite simple continued fraction `[a0; a1, ..., ak]` from right to left. -/
def continuedFraction : List ℕ → ℚ
  | [] => 0
  | a :: rest => (a : ℚ) + (continuedFraction rest)⁻¹

/-- A positive integer is a term exactly when it is the denominator of a nonempty finite simple
continued fraction all of whose partial quotients are `1` or `2`. -/
def IsDenominator (d : ℕ) : Prop :=
  ∃ partialQuotients : List ℕ,
    partialQuotients ≠ [] ∧
      (∀ a ∈ partialQuotients, a = 1 ∨ a = 2) ∧
      (continuedFraction partialQuotients).den = d

/-- The OEIS sequence, indexed from `0`; `Nat.nth` starts at zero while A228803 has offset `1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsDenominator (n + 1)

/-- The terms of A228803 are precisely the denominators described in the OEIS name, listed in
strictly increasing order. -/
theorem main : Set.range a = {d : ℕ | IsDenominator d} ∧ StrictMono a := by
  sorry

end OMA.S_oeis_a228803

