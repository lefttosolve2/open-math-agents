import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polynomial solutions of the Robin wedge problem at every degree cutoff

Source https://mathoverflow.net/questions/283385 by Maximilian Bernkopf.
Argument and formalization by @siddsg7.

The question asks for an analytically tractable construction. We give an
exact criterion in the class of harmonic polynomials for every opening ω
and every nonzero complex Robin coefficient α, with no growth condition
at infinity. A solution of degree at most N exists and is nonzero iff
some d ≤ N satisfies cos(dω/2) = 0. Equivalently ω/π has odd numerator
in lowest terms and denominator at most N. No assertion about other
classes of special functions is needed for this construction.

Measure the polar angle θ from the bisector, so the rays are at ±ω/2.
The coefficients a,b represent
  ∑ r^j (a j cos(jθ) + b j sin(jθ)),   b 0 = 0.
These are precisely the harmonic polynomials, by the real and imaginary
parts of powers of x+iy, allowing complex coefficients. For the ray
θ = εω/2 the outward derivative is ε/r times the angular derivative.
Thus ray below is exactly the coefficient of r^j in ∂ₙu + αu there.
Vanishing for every r > 0 is equivalent to all these coefficients
vanishing. The two boundary signs are both included.

To construct an example, take the smallest such d. Set b = 0 and a d = 1.
Going downwards, set
  a j = (j+1) sin((j+1)ω/2) a (j+1) / (α cos(jω/2)).
Set higher terms to zero. For instance at ω = π/2 this gives, in bisector
coordinates, x²−y² + (2√2/α)x + 2/α². The necessity proof rules out
nonzero odd components by ascending induction and even components by
descending induction when no cosine vanishes.
-/

namespace OMA.S_mo_283385
noncomputable section

def C (ω : ℝ) (j : ℕ) : ℂ := Real.cos ((j : ℝ) * ω / 2)
def S (ω : ℝ) (j : ℕ) : ℂ := Real.sin ((j : ℝ) * ω / 2)

def ray (ω : ℝ) (α : ℂ) (a b : ℕ → ℂ) (j : ℕ) (ε : ℂ) : ℂ :=
  ((j : ℂ) + 1) * (-(S ω (j+1)) * a (j+1) + ε * C ω (j+1) * b (j+1)) +
    α * (C ω j * a j + ε * S ω j * b j)

def Claim : Prop :=
  ∀ (ω : ℝ) (α : ℂ) (N : ℕ), 0 < ω → ω < 2 * Real.pi → α ≠ 0 →
    ((∃ a b : ℕ → ℂ, b 0 = 0 ∧ (∀ j, N < j → a j = 0 ∧ b j = 0) ∧
      (∃ j, a j ≠ 0 ∨ b j ≠ 0) ∧
      ∀ j, ray ω α a b j 1 = 0 ∧ ray ω α a b j (-1) = 0) ↔
    ∃ d : ℕ, d ≤ N ∧ C ω d = 0)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_283385
