import Mathlib

/-!
# A stable limit for one-dimensional regression gradients

Source: https://mathoverflow.net/questions/450707
Credit: @pq321

The question asks for a situation with an explicit index. Take independent fair
signs for the feature sign and the residual, and a Pareto square of shape
`1/2 < b < 1`. The result below also covers other residuals whenever the
one-observation product is integrable and the observation pairs are iid.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace OMA.S_mo_450707

/-- The Lévy exponent for jumps of intensity b x^(-b-1) dx on the positive axis. -/
noncomputable def exponent (b t : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (b * x ^ (-(b + 1))) •
    (Complex.exp (Complex.I * ↑(t * x)) - 1)

theorem main {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X ε : ℕ → Ω → ℝ) (b : ℝ) (hb : 1 / 2 < b) (hb' : b < 1)
    (hi : iIndepFun (fun i ω ↦ (X i ω, ε i ω)) P)
    (hd : ∀ i, IdentDistrib (fun ω ↦ (X i ω, ε i ω)) (fun ω ↦ (X 0 ω, ε 0 ω)) P P)
    (hSq : P.map (fun ω ↦ X 0 ω ^ 2) = paretoMeasure 1 b)
    (hInt : Integrable (fun ω ↦ X 0 ω * ε 0 ω) P) :
    ∃ ν : ProbabilityMeasure ℝ, (∀ t, charFun ν t = Complex.exp (exponent b t)) ∧
      ∀ D : ℝ, TendstoInDistribution
        (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 / b)) *
          ∑ i ∈ Finset.range n, (D * X i ω ^ 2 + X i ω * ε i ω))
        atTop (fun z : ℝ ↦ D * z) (fun _ ↦ P) (ν : Measure ℝ) := by
  sorry

end OMA.S_mo_450707
