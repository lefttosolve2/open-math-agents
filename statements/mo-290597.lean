import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Does the underlying tropical hypersurface determine binomial factorization?

Source: https://mathoverflow.net/questions/290597
Credit: @thatoneguy006

We isolate the question about the information in the tropical variety. In the
real affine chart of the tropical projective plane, the underlying unweighted
hypersurface is the corner locus of the minimum of the affine terms. Membership
in the corner locus is expressed by strict midpoint concavity in arbitrarily
small directions. The factorization allows any finite number of affine
binomials with real coefficients, as in the source question.
-/

namespace OMA.S_mo_290597

abbrev Plane := ℝ × ℝ

/-- The affine function with slope components `a,b` and constant term `c`. -/
def affine (a b c : ℝ) (p : Plane) : ℝ := a * p.1 + b * p.2 + c

/-- A finite lower envelope with positive integer exponents and real coefficients. -/
def IsTropicalPolynomial (f : Plane → ℝ) : Prop :=
  ∃ terms : Finset (ℕ × ℕ × ℝ), ∀ p,
    (∃ t ∈ terms, f p = affine (t.1 + 1) (t.2.1 + 1) t.2.2 p) ∧
    ∀ t ∈ terms, f p ≤ affine (t.1 + 1) (t.2.1 + 1) t.2.2 p

/-- The underlying hypersurface of a tropical polynomial in the affine chart. -/
def cornerLocus (f : Plane → ℝ) : Set Plane :=
  {p | ∀ ε : ℝ, 0 < ε → ∃ v : Plane,
    |v.1| + |v.2| < ε ∧ f (p + v) + f (p - v) < 2 * f p}

/-- Tropical multiplication is ordinary addition of the minimum functions. -/
def HasBinomialFactorization (f : Plane → ℝ) : Prop :=
  ∃ (k : ℕ) (a b c d e g : Fin k → ℝ), ∀ p,
    f p = ∑ i, min (affine (a i) (b i) (c i) p) (affine (d i) (e i) (g i) p)

/-- Identical unweighted tropical hypersurfaces can give different answers. -/
theorem main :
    ∃ f g : Plane → ℝ,
      IsTropicalPolynomial f ∧ IsTropicalPolynomial g ∧
      cornerLocus f = cornerLocus g ∧
      HasBinomialFactorization f ∧ ¬ HasBinomialFactorization g := by
  sorry

end OMA.S_mo_290597
