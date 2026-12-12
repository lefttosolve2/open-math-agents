import Mathlib

/-!
# Cycle length and total count of Gauss reduced indefinite binary quadratic forms

Source: https://mathoverflow.net/questions/264315
Credit: @jhnns-lng

The question (Will Jagy) uses this notion of reduction, from Franz's book (Theorem 1.36,
formula 1.34): the form `⟨a, b, c⟩ = a x^2 + b x y + c y^2` is reduced of discriminant `d` if
`gcd(a, b, c) = 1`, `d = b^2 - 4 a c`, `a c < 0` and `b > |a + c|`. The discriminant `d` is
positive and not a square. Hickerson and Cohn bound the period of the continued fraction of
`√d` by a constant times `√d log d`, and the question asks whether `C_j √d log d` is a provable
upper bound for the two related quantities computed there:

1. the total number of reduced forms of discriminant `d`;
2. the length of each individual Gauss–Lagrange cycle of reduced forms of discriminant `d`.

`main` states that the answer to both is yes: there is one real constant `C` that works for
every positive non-square `d` (one constant for both quantities is equivalent to one constant
each, take the larger). For `d > 1` the bound `C √d log d` is positive, so the bound for all `d` and
the bound for all large `d` are the same statement.

Conventions.
* `reducedForms d` is a `Finset`: every reduced form has `|a|, |b|, |c| ≤ d`, since
  `-4 a c > 0` gives `b^2 < d`, and then `|a| |c| = (d - b^2) / 4 < d` with `a, c ≠ 0`.
  So filtering the box `[-d, d]^3` loses nothing.
* The cycle of a reduced form `f` is taken to be the set of reduced forms of discriminant `d`
  that are properly equivalent to `f` (equivalent under `SL(2, ℤ)`). By the classical cycle
  theorem for indefinite forms, the reduced forms in one proper equivalence class are exactly
  one cycle of the reduction (neighbour) operator, so its size is the cycle length `L` of the
  source's first table (for `d = 5`, the cycle of `⟨1, 1, -1⟩` is `{⟨1, 1, -1⟩, ⟨-1, 1, 1⟩}`,
  of length 2 as listed there). The form `f` transformed by `[[p, q], [r, s]]` is
  `f(p x + q y, r x + s y)`.
* With these definitions `reducedForms d` has 2, 4, 6, 8, 10, 12, 18 elements for
  `d = 5, 12, 17, 28, 41, 57, 73`, as in the source's second table.
-/

namespace OMA.S_mo_264315

/-- `⟨a, b, c⟩` is a reduced form of discriminant `d` in the sense of the source. -/
def IsReduced (d a b c : ℤ) : Prop :=
  Int.gcd (Int.gcd a b) c = 1 ∧ b ^ 2 - 4 * a * c = d ∧ a * c < 0 ∧ |a + c| < b

/-- The finite set of reduced forms `⟨a, b, c⟩` of discriminant `d`. -/
noncomputable def reducedForms (d : ℤ) : Finset (ℤ × ℤ × ℤ) := by
  classical
  exact ((Finset.Icc (-d) d) ×ˢ (Finset.Icc (-d) d) ×ˢ (Finset.Icc (-d) d)).filter
    (fun f => IsReduced d f.1 f.2.1 f.2.2)

/-- `g` is properly equivalent to `f`: `g(x, y) = f(p x + q y, r x + s y)` for some integer
matrix `[[p, q], [r, s]]` of determinant 1. -/
def ProperlyEquivalent (f g : ℤ × ℤ × ℤ) : Prop :=
  ∃ p q r s : ℤ, p * s - q * r = 1 ∧
    g.1 = f.1 * p ^ 2 + f.2.1 * p * r + f.2.2 * r ^ 2 ∧
    g.2.1 = 2 * f.1 * p * q + f.2.1 * (p * s + q * r) + 2 * f.2.2 * r * s ∧
    g.2.2 = f.1 * q ^ 2 + f.2.1 * q * s + f.2.2 * s ^ 2

/-- The Gauss–Lagrange cycle of the reduced form `f` of discriminant `d`: the reduced forms of
discriminant `d` properly equivalent to `f`. -/
noncomputable def cycle (d : ℤ) (f : ℤ × ℤ × ℤ) : Finset (ℤ × ℤ × ℤ) :=
  by classical exact (reducedForms d).filter (fun g => ProperlyEquivalent f g)

theorem main : ∃ C : ℝ, ∀ d : ℤ, 0 < d → ¬ IsSquare d →
    ((reducedForms d).card : ℝ) ≤ C * Real.sqrt d * Real.log d ∧
    ∀ f ∈ reducedForms d, ((cycle d f).card : ℝ) ≤ C * Real.sqrt d * Real.log d := by
  sorry

end OMA.S_mo_264315
