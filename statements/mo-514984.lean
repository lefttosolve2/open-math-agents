import Mathlib

/-! Source: https://mathoverflow.net/questions/514984
The coefficients used for the cobordism generator are the integer Bézout
coefficients in Buchstaber and Ustinov, equations (2.18) and (9.3). -/

namespace OMA.S_mo_514984

def binomialGcd (n : ℕ) : ℕ :=
  (Finset.range n).gcd fun i => (n + 1).choose (i + 1)

def IsGeneratorChoice (n : ℕ) (weights : ℕ → ℤ) : Prop :=
  ∑ i ∈ Finset.range n, weights i * ((n + 1).choose (i + 1) : ℤ) =
    (binomialGcd n : ℤ)

noncomputable def generator {R : Type} [CommRing R] (n : ℕ) (weights : ℕ → ℤ)
    (law : MvPowerSeries (Fin 2) R) : R :=
  ∑ i ∈ Finset.range n, (weights i : R) *
    MvPowerSeries.coeff (Finsupp.single 0 (i + 1) + Finsupp.single 1 (n - i)) law

/-- Does the agreement in even degrees continue, allowing the generator choices
in the cited paper? The normalized logarithm is g, law is its formal group law,
and reciprocal is the reciprocal of g's derivative. -/
theorem main : ∀ n : ℕ, 2 ≤ n → Even n →
    ∃ weights : ℕ → ℤ, IsGeneratorChoice n weights ∧
      ∀ (R : Type) [CommRing R] [Algebra ℚ R]
        (g reciprocal : PowerSeries R) (law : MvPowerSeries (Fin 2) R),
        g.constantCoeff = 0 → PowerSeries.coeff 1 g = 1 →
        law.constantCoeff = 0 →
        g.subst law = g.subst (MvPowerSeries.X 0) + g.subst (MvPowerSeries.X 1) →
        PowerSeries.derivative R g * reciprocal = 1 →
        generator n weights law = PowerSeries.coeff n reciprocal := by sorry

end OMA.S_mo_514984
