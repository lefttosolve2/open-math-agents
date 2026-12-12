import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Spikes in the slope uncertainty of a digitized line

Source: https://mathoverflow.net/questions/55535
Credit: @siddsg7. The floor convention is as in the MO discussion.
Background: Dirichlet approximation and Cassels' shrinking lemma,
both available in Mathlib. The latter is used on the real line.

The suggested O(n⁻²) is false for almost every slope, simultaneously
for ALL intercepts. At scale n if a lies within 1/(nq) of p/q, that
rational is inside the closed uncertainty interval. Both endpoints
have denominator at most n. One differs from p/q, so the width is at
least 1/(nq). Taking n a large multiple of q gives the spikes.
-/
namespace OMA.S_mo_55535
open Finset Filter MeasureTheory
noncomputable section

def pairs (n : ℕ) := (Icc 1 n ×ˢ Icc 1 n).filter (fun z : ℕ × ℕ => z.1 < z.2)
def digit (a b : ℝ) (i : ℕ) := ⌊i * a + b + 1/2⌋
def bound (a b : ℝ) (c : ℤ) (z : ℕ × ℕ) : ℝ :=
  ((digit a b z.2 - digit a b z.1 + c : ℤ) : ℝ) / ((z.2 - z.1 : ℕ) : ℝ)
def width (n : ℕ) (a b : ℝ) : ℝ :=
  if h : (pairs n).Nonempty then
    (pairs n).inf' h (bound a b 1) - (pairs n).sup' h (bound a b (-1))
  else 0

def Claim : Prop :=
  (∀ (a b : ℝ) (n q : ℕ) (p : ℤ), 2 ≤ n → 0 < q →
    |a - p / (q : ℝ)| * (n * (q : ℝ)) < 1 → 1 ≤ n * (q : ℝ) * width n a b) ∧
  (∀ᵐ a : ℝ, ∀ M : ℕ, ∃ᶠ n : ℕ in atTop, ∀ b : ℝ, M < (n : ℝ)^2 * width n a b) ∧
  (∀ (a : ℝ) (n : ℕ), 4 ≤ n → ∃ (q : ℕ) (p : ℤ), 0 < q ∧ 4*q ≤ n ∧
    n * |q*a-p| ≤ 4 ∧ ∀ b : ℝ, n * (q : ℝ) * width n a b ≤ 8) ∧
  ∀ (a b : ℝ), (∃ C : ℝ, ∀ n : ℕ, 4 ≤ n → (n:ℝ)^2 * width n a b ≤ C) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) (p : ℤ), 0 < q → c ≤ (q:ℝ) * |q*a-p|
end
theorem main : Claim := by
  sorry
end OMA.S_mo_55535
