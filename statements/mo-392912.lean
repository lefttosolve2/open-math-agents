import Mathlib
/-! # A result of the covering number
https://mathoverflow.net/questions/392912 -/
namespace OMA.S_mo_392912
open MeasureTheory Set
open scoped ENNReal
abbrev Index (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable def modulus {d : ℕ} {Ω : Type*} (f : Index d → Ω → ℝ) (δ r : ℝ) (w : Ω) : ℝ≥0∞ :=
  ⨆ p : {p : Index d × Index d // dist p.1 p.2 ≤ δ}, edist (f p.val.1 w) (f p.val.2 w) ^ r

theorem main : ∀ (d : ℕ), 0 < d → ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Index d → Ω → ℝ) (r v : ℝ),
    1 ≤ r → 0 < v → (∀ x, Measurable (f x)) →
    (∀ x y, P.map (f x) = P.map (f y)) →
    (∃ B : ℝ, ∀ x w, |f x w| ≤ B) →
    (∀ δ : ℝ, 0 < δ → Measurable (modulus f δ r) ∧
      (∫⁻ w, modulus f δ r w ∂P) ≤ ENNReal.ofReal δ ^ v) →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ s : Finset (Index d),
      (s.card : ℝ) ≤ C * (1 / ε) ^ ((d : ℝ) / v) ∧
      ∀ x, ∃ y ∈ s, eLpNorm (fun w => f x w - f y w) (ENNReal.ofReal r) P ≤ ENNReal.ofReal ε := by sorry
end OMA.S_mo_392912
