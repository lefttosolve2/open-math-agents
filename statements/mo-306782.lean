import Mathlib

/-!
# Compactness of operators of Markov processes

Source: https://mathoverflow.net/questions/306782
Credit: @johworks

The process enters the question through its transition kernels. The operators
act on real L¹. The resolvent integral is the Bochner integral in that space.
-/

namespace OMA.S_mo_306782

open MeasureTheory ProbabilityTheory

abbrev LOne {E : Type*} [MeasurableSpace E] (μ : Measure E) := Lp ℝ 1 μ

noncomputable def resolvent {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (P : ℝ → LOne μ →L[ℝ] LOne μ) (α : ℝ) (f : LOne μ) : LOne μ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) • P t f

theorem main :
  ∀ {E : Type*} [MetricSpace E] [LocallyCompactSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (K : ℝ → Kernel E E) (P : ℝ → LOne μ →L[ℝ] LOne μ)
    (hMarkov : ∀ t, 0 ≤ t → IsMarkovKernel (K t))
    (hSymmetric : ∀ t, 0 < t → (K t).IsReversible μ)
    (hZero : K 0 = Kernel.id)
    (hTransition : ∀ s t, 0 ≤ s → 0 ≤ t → K (s + t) = (K t).comp (K s))
    (hAction : ∀ t, 0 ≤ t → ∀ f : LOne μ,
      ∀ᵐ x ∂μ, (P t f) x = ∫ y, f y ∂(K t x))
    (hContraction : ∀ t, 0 ≤ t → ‖P t‖ ≤ 1)
    (hContinuous : ∀ f : LOne μ, ContinuousOn (fun t => P t f) (Set.Ici 0)),
    ((∀ α : ℝ, 0 < α → IsCompactOperator (resolvent P α)) ↔
      (∀ t : ℝ, 0 < t → IsCompactOperator (P t))) ∧
    ((∀ α : ℝ, 0 < α → IsCompactOperator (resolvent P α)) →
      ∃ t : ℝ, 0 < t ∧ IsCompactOperator (P t)) := by
  sorry

end OMA.S_mo_306782
