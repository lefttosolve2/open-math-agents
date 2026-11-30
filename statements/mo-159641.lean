import Mathlib

/-!
# Finite-jet representation of stationary independently scattered processes

Source: https://mathoverflow.net/questions/159641
Credit: @matteson

This states the displayed Gel'fand conjecture, using the equivalent characteristic-functional
formulation on the real smooth compactly supported test-function space with its usual LF topology.
A characteristic functional is continuous, normalized at zero, and positive definite. Stationarity
is translation invariance; independent values are expressed by multiplicativity for disjoint
supports. These equivalences are recorded in M. M. Rao, Local functionals and generalized random
fields with independent values, Theory of Probability and its Applications 16 (1971), Section 3,
https://doi.org/10.1137/1116050 . Its finite-order theorems assume finite order, which is not an
assumption here. The follow-up request for a converse characterization of the densities is not
part of the displayed conjecture.

Supports in the independence condition are the nonzero sets of the test functions, equivalently
the condition that their pointwise product vanishes (Rao, Section 3). Finite jets include the
zeroth derivative. The density is complex valued and continuous, as in the source; no moment,
Gaussianity, finite-order, or differentiability hypothesis on that density is imposed.
-/

namespace OMA.S_mo_159641

open MeasureTheory

abbrev Test := TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤

/-- The quadratic form used in positive definiteness of a characteristic functional. -/
noncomputable def characteristicQuadratic (L : Test → ℂ) (n : ℕ)
    (φ : Fin n → Test) (c : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, star (c i) * c j * L (φ j - φ i)

/-- A normalized continuous positive-definite functional on the real test-function space. -/
def IsCharacteristicFunctional (L : Test → ℂ) : Prop :=
  Continuous L ∧ L 0 = 1 ∧
    ∀ (n : ℕ) (φ : Fin n → Test) (c : Fin n → ℂ),
      (characteristicQuadratic L n φ c).im = 0 ∧
      0 ≤ (characteristicQuadratic L n φ c).re

/-- Translations are quantified by their pointwise formula, without choosing a bundled operator. -/
def IsStationary (L : Test → ℂ) : Prop :=
  ∀ (a : ℝ) (φ ψ : Test), (∀ t, ψ t = φ (t + a)) → L ψ = L φ

/-- The characteristic-functional form of independent values at every point. -/
def HasIndependentValues (L : Test → ℂ) : Prop :=
  ∀ φ ψ : Test, Disjoint (Function.support φ) (Function.support ψ) →
    L (φ + ψ) = L φ * L ψ

/-- The finite jet at a point, including the value as derivative of order zero. -/
noncomputable def jet (n : ℕ) (φ : Test) (t : ℝ) : Fin (n + 1) → ℝ :=
  fun i => iteratedDeriv i.val (φ : ℝ → ℝ) t

theorem main :
    ∀ L : Test → ℂ, IsCharacteristicFunctional L → IsStationary L →
      HasIndependentValues L →
      ∃ (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℂ),
        Continuous f ∧ f 0 = 0 ∧
        ∀ φ : Test, L φ = Complex.exp (∫ t : ℝ, f (jet n φ t)) := by
  sorry

end OMA.S_mo_159641
