import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent small modular multiples of a repeated tensor
Source: Turbo, https://mathoverflow.net/questions/312076
Construction and proof by @siddsg7.

We use the specified full length 2^(tk) of w, indexing each of k tensor
factors by its t binary choices. The vector being reduced is w itself, so
that the comparison for independence is in the same real vector space.
The source uses L for the number of distinct values in this vector. We do
not collapse equal entries before taking discrepancy. That would change
the dimension of the point set and give a different problem.

As suggested by the rank-one rule at the end of the question, the p points
are the componentwise fractional parts of j*w/p for j = 0,...,p-1.
We allow f to be any upper bound on the absolute normalized counting error
over half-open boxes, in particular the discrepancy itself. Two equal
coordinates force a lower bound of 1/4. We exhibit independent lifts for
every prime p, so neither the approximate relation involving L nor the
size restriction [n,2n] on the pairwise coprime factors is required.
The multiplier is specified by its nonzero residue class modulo p.
The final inequality exhibits a nonzero 2-by-2 minor, certifying real
linear independence. The lift uses different integer representatives at
two equal coordinates, which the congruences and stated box permit.
-/
namespace OMA.S_mo_312076
noncomputable section
open Finset

abbrev Index (t k : ℕ) := Fin k → Fin t → Bool

def tensor {t k : ℕ} (a : Fin t → Bool → ℕ) (u : Index t k) : ℕ :=
  ∏ j, ∏ i, a i (u j i)

def BoxBound {ι : Type} [Fintype ι] (p : ℕ) (w : ι → ℕ) (f : ℝ) : Prop :=
  ∀ l h : ι → ℝ, (∀ i, 0 ≤ l i ∧ l i < h i ∧ h i ≤ 1) →
    |(((range p).filter fun j => ∀ i,
        (((j * w i) % p : ℕ) : ℝ) / p ∈ Set.Ico (l i) (h i)).card : ℝ) / p
      - ∏ i, (h i - l i)| ≤ f

def Claim : Prop :=
  ∀ (t k p : ℕ), 2 ≤ k → k < t → p.Prime →
    ∀ (a : Fin t → Bool → ℕ),
    (∀ i b j c, (i, b) ≠ (j, c) → Nat.Coprime (a i b) (a j c)) →
    let w : Index t k → ℕ := tensor a
    ∀ (f : ℝ), BoxBound p w f →
      1 / 4 ≤ f ∧ ∃ (m : ZMod p) (r : Index t k → ℤ), m ≠ 0 ∧
        (∀ i, (r i : ZMod p) = m * w i) ∧
        (∀ i, |(r i : ℝ)| ≤ 1 + p * f ^ ((2 : ℝ) ^ t)⁻¹) ∧
        ∃ i j, (r i : ℝ) * w j ≠ (r j : ℝ) * w i

theorem main : Claim := by
  sorry
end
end OMA.S_mo_312076
