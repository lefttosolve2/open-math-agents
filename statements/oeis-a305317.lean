import Mathlib

/-!
# A305317: the Markoff uniqueness conjecture

Source: https://oeis.org/A305317

The entry numbers the Markoff triples `x, y, m` with largest member `m` and
records the period lengths of the associated quadratic irrationals.  This
numbering assumes the Markoff–Frobenius uniqueness conjecture: every Markoff
number is the largest member of a unique triple, up to permutation.  The
statement below is exactly that uniqueness, with the two smaller entries
ordered by `x ≤ y ≤ m`.
-/

namespace OMA.S_oeis_a305317

/-- A positive integer solution of the Markoff equation `x² + y² + z² = 3xyz`. -/
def MarkoffTriple (x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z

/-- `m` is a Markoff number: the largest entry of some Markoff triple. -/
def MarkoffNumber (m : ℕ) : Prop :=
  ∃ x y : ℕ, x ≤ y ∧ y ≤ m ∧ MarkoffTriple x y m

/-- The Markoff–Frobenius uniqueness conjecture, in ordered form. -/
theorem main :
    ∀ m x y x' y' : ℕ,
      MarkoffTriple x y m → MarkoffTriple x' y' m →
        x ≤ y → y ≤ m → x' ≤ y' → y' ≤ m → x = x' ∧ y = y' := by
  sorry

end OMA.S_oeis_a305317
