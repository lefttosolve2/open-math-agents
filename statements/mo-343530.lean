import Mathlib

/-! # Principal symbol of a non-local operator and Atiyah–Singer index formula
https://mathoverflow.net/questions/343530 -/
namespace OMA.S_mo_343530
open scoped ContDiff
/-- Uniform Hörmander estimates for an x-independent symbol. -/
def OfOrder (m : ℝ) (a : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ ξ : ℝ,
    |iteratedDeriv k a ξ| ≤ C * (1 + |ξ|) ^ (m - k)
/-- Equality of representatives modulo symbols of order m-1. -/
def SamePrincipal (m : ℝ) (a b : ℝ → ℝ) : Prop := OfOrder (m-1) (a-b)

def EllipticAtOrder (m : ℝ) (a : ℝ → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ R : ℝ, ∀ ξ : ℝ, R ≤ |ξ| → c * (1 + |ξ|) ^ m ≤ |a ξ|

noncomputable def gaussian : ℝ → ℝ := fun ξ => Real.exp (-ξ^2/2)

/-- Given the stated symbol estimates, the Gaussian has zero principal class
and is not elliptic. Identity plus the same nonlocal convolution has class one. -/
theorem main : (∀ m : ℝ, OfOrder m gaussian) →
    (∀ m : ℝ, SamePrincipal m gaussian 0 ∧ ¬ EllipticAtOrder m gaussian) ∧
    SamePrincipal 0 (1 + gaussian) 1 ∧ EllipticAtOrder 0 (1 + gaussian) := by sorry
end OMA.S_mo_343530
