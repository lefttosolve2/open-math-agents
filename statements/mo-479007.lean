import Mathlib

/-!
Source: https://mathoverflow.net/questions/479007
Credit: @sturdy4days

The source asks for a proof of the displayed equivalence avoiding the
classification of local fields and the Artin–Schreier theorem. The mathematical
claim concerns one exponent for a field acting on the unit spheres in every
finite dimension. For a measurable set of finite positive additive Haar
measure, the modulus at a nonzero scalar is the ratio of the measure of its
scalar image to its measure.
-/

namespace OMA.S_mo_479007

open MeasureTheory
open scoped NNReal ENNReal

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
    [T2Space K] [LocallyCompactSpace K]

/-- The additive Haar modulus of scalar multiplication, extended by zero. -/
noncomputable def modulus (x : K) : ℝ≥0 := by
  classical
  exact if h : x = 0 then 0 else distribHaarChar K (Units.mk0 x h)

/-- The p-length built from the normalized field modulus, including p = ∞. -/
noncomputable def pLength {n : ℕ} (p : ℝ≥0∞) (x : Fin n → K) : ℝ :=
  if p = ∞ then ((Finset.univ.sup (fun i => modulus (x i)) : ℝ≥0) : ℝ) else
    (∑ i, (modulus (x i) : ℝ) ^ p.toReal) ^ (1 / p.toReal)

/-- In each dimension the linear p-length isometries act transitively on the
unit sphere. The isometries must preserve lengths of all vectors. -/
def transitiveInEveryDimension (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T2Space K] [LocallyCompactSpace K] (p : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → K), pLength p x = 1 → pLength p y = 1 →
    ∃ L : (Fin n → K) ≃ₗ[K] (Fin n → K), (∀ v, pLength p (L v) = pLength p v) ∧ L x = y

/-- For a nondiscrete locally compact field, is the critical exponent exactly
the degree of its algebraic closure, with any infinite degree read as ∞? -/
theorem main : ∀ (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
    [T2Space K] [LocallyCompactSpace K] (_ : ¬ DiscreteTopology K)
    (p : ℝ≥0∞), 1 ≤ p →
    (transitiveInEveryDimension K p ↔ p = (Module.rank K (AlgebraicClosure K)).toENat.toENNReal) := by
  sorry

end OMA.S_mo_479007
