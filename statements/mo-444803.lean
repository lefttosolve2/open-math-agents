import Mathlib

/-!
# Existence of a domain with simple Dirichlet eigenvalues

Source: https://mathoverflow.net/questions/444803
Credit: @xstreck1
-/

namespace OMA.S_mo_444803

open MeasureTheory Set
open scoped ContDiff BigOperators

abbrev Space := Fin 3 → ℝ
abbrev MetricMatrix := Matrix (Fin 3) (Fin 3) ℝ

/-- A smooth boundary is locally the regular zero set of a defining function,
with the domain on its negative side. -/
def SmoothBoundary (Ω : Set Space) : Prop :=
  ∀ x ∈ frontier Ω, ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
    ∃ ρ : Space → ℝ, ContDiffOn ℝ ∞ ρ U ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      ∀ y ∈ U, (y ∈ Ω ↔ ρ y < 0)

noncomputable def partialDeriv (u : Space → ℝ) (i : Fin 3) (x : Space) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

def TestFunction (Ω : Set Space) (φ : Space → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- For an interior-smooth function, membership in H¹₀ is approximation
in L² of the function and its first derivatives by the same test function. -/
def ZeroDirichlet (Ω : Set Space) (u : Space → ℝ) : Prop :=
  ∀ ε : ENNReal, 0 < ε → ∃ φ : Space → ℝ, TestFunction Ω φ ∧
    eLpNorm (fun x => u x - φ x) 2 (volume.restrict Ω) < ε ∧
    ∀ i, eLpNorm (fun x => partialDeriv u i x - partialDeriv φ i x)
      2 (volume.restrict Ω) < ε

/-- The weak equation for the negative Laplace–Beltrami operator in coordinates.
Interior elliptic regularity lets us use smooth representatives. -/
def EigenEquation (g : Space → MetricMatrix) (Ω : Set Space) (eigenvalue : ℝ)
    (u : Space → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u Ω ∧ ZeroDirichlet Ω u ∧
  ∀ φ : Space → ℝ, TestFunction Ω φ →
    (∫ x in Ω, Real.sqrt (g x).det *
      (∑ i, ∑ j, (g x)⁻¹ i j * partialDeriv u i x * partialDeriv φ j x)) =
    eigenvalue * ∫ x in Ω, Real.sqrt (g x).det * u x * φ x

/-- Simplicity is expressed in the real eigenspace, restricting representatives
to the domain where the equation holds. -/
def SimpleDirichletSpectrum (g : Space → MetricMatrix) (Ω : Set Space) : Prop :=
  ∀ (eigenvalue : ℝ) (u v : Space → ℝ), EigenEquation g Ω eigenvalue u → EigenEquation g Ω eigenvalue v →
    (∃ x ∈ Ω, u x ≠ 0) → ∃ c : ℝ, ∀ x ∈ Ω, v x = c * u x

theorem main :
    ∀ K : Set Space, IsCompact K → ∀ g : Space → MetricMatrix,
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x, (g x).PosDef) → (∀ x ∉ K, g x = 1) →
    ∃ Ω : Set Space, IsOpen Ω ∧ IsConnected Ω ∧ Ω ≠ univ ∧ K ⊆ Ω ∧
      SmoothBoundary Ω ∧ SimpleDirichletSpectrum g Ω := by
  sorry

end OMA.S_mo_444803
