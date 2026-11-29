import Mathlib

namespace OMA.S_mo_72473

open MeasureTheory Set

open Classical in
noncomputable def weight {X : Type*} (c : ℝ) (s : Set X) (x : X) : ℝ :=
  if x ∈ s then c else 1

noncomputable def means {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (c : ℝ) : Set ℝ :=
  Set.range (fun s : {s : Set X // MeasurableSet s} =>
    (∫ x, weight c s.val x * f x ∂μ) / (∫ x, weight c s.val x ∂μ))

noncomputable def intervalLaw : Measure (Icc (0 : ℝ) 1) :=
  volume.comap Subtype.val

def balanceFormula {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (c : ℝ) : Prop :=
  ∀ a : ℝ, c * (∫ x, max (a - f x) 0 ∂μ) = (∫ x, max (f x - a) 0 ∂μ) ↔
    a = if c ≤ 1 then sSup (means μ f c) else sInf (means μ f c)

theorem main : ∀ c : ℝ, 0 < c →
    (∀ f : Icc (0 : ℝ) 1 → ℝ, Integrable f intervalLaw → balanceFormula intervalLaw f c) ∧
    (∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
      balanceFormula (ProbabilityTheory.uniformOn Set.univ) f c) := by
  sorry

end OMA.S_mo_72473
