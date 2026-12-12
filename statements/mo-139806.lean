import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

namespace OMA.S_mo_139806

open MeasureTheory
open scoped ENNReal

/-- Partial derivative `∂_x v(x, y)` with respect to the first coordinate. -/
noncomputable def partialX (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun x : ℝ => v (x, z.2)) z.1

/-- Partial derivative `∂_y v(x, y)` with respect to the second coordinate. -/
noncomputable def partialY (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun y : ℝ => v (z.1, y)) z.2

/-- Mixed partial derivative `∂_y^b (∂_x^a v)` indexed by `α = (a, b) ∈ ℕ × ℕ`. -/
noncomputable def mixedPartial (α : ℕ × ℕ) (v : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialY^[α.2] (partialX^[α.1] v)

/-- Weighted Lebesgue measure `ω(x, y) dμ` on `ℝ²`. -/
noncomputable def weightMeasure (ω : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (ω z))

/-- Multi-indices `α = (α₁, α₂)` of total order `|α| = α₁ + α₂ ≤ k`. -/
abbrev MultiIndex (k : ℕ) : Type :=
  {α : Fin (k + 1) × Fin (k + 1) // (α.1 : ℕ) + (α.2 : ℕ) ≤ k}

/-- The smooth core `C^{k,p}(ℝ², ω)` of `k`-times continuously differentiable functions on `ℝ²`
with finite weighted Sobolev `p`-norm `(∑_{|α| ≤ k} ∫ |∂^α v|^p ω dμ)^{1/p}`. -/
def InSmoothSobolevCore (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) (v : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ k v ∧
    ∀ α : MultiIndex k, MemLp (mixedPartial (α.1.1, α.1.2) v) p (weightMeasure ω)

/-- Ambient `ℓ^p` jet space `⨁_{|α| ≤ k} L^p(ℝ², ω)` carrying the weighted Sobolev `p`-norm. -/
abbrev SobolevJet (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) : Type :=
  WithLp p (MultiIndex k → Lp ℝ p (weightMeasure ω))

/-- Isometric jet embedding of a smooth-core function `v ∈ C^{k,p}(ℝ², ω)`. -/
noncomputable def jetOfSmooth {ω : ℝ × ℝ → ℝ} {k : ℕ} {p : ℝ≥0∞}
    (v : ℝ × ℝ → ℝ) (hv : InSmoothSobolevCore ω k p v) : SobolevJet ω k p :=
  WithLp.toLp p fun α : MultiIndex k => (hv.2 α).toLp (mixedPartial (α.1.1, α.1.2) v)

/-- Image of the smooth core `C^{k,p}(ℝ², ω)` inside `SobolevJet ω k p`. -/
def smoothJetRange (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) : Set (SobolevJet ω k p) :=
  {u | ∃ (v : ℝ × ℝ → ℝ) (hv : InSmoothSobolevCore ω k p v), u = jetOfSmooth v hv}

/-- The weighted Sobolev space `W^{k,p}(ℝ², ω)`, defined as the completion (closure in
`⨁_{|α| ≤ k} L^p(ℝ², ω)` under the weighted Sobolev `p`-norm) of `C^{k,p}(ℝ², ω)`. -/
noncomputable def weightedSobolevSpace (ω : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (SobolevJet ω k p) :=
  (Submodule.span ℝ (smoothJetRange ω k p)).topologicalClosure

/-- A bounded linear operator `T : W^{k,p}(ℝ², ω) →L[ℝ] W^{k-1,q}(ℝ², ω)` represents `∂_x` when
`∂_x` maps `C^{k,p}(ℝ², ω)` into `C^{k-1,q}(ℝ², ω)` and `T` equals `∂_x` on `C^{k,p}(ℝ², ω)`. -/
def ExtendsPartialX (ω : ℝ × ℝ → ℝ) (k : ℕ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (T : weightedSobolevSpace ω k p →L[ℝ] weightedSobolevSpace ω (k - 1) q) : Prop :=
  ∀ (v : ℝ × ℝ → ℝ) (hv : InSmoothSobolevCore ω k p v) (u : weightedSobolevSpace ω k p),
    (u : SobolevJet ω k p) = jetOfSmooth v hv →
      ∃ htv : InSmoothSobolevCore ω (k - 1) q (partialX v),
        (T u : SobolevJet ω (k - 1) q) = jetOfSmooth (partialX v) htv

/-- Simultaneous validity of conditions (1), (2), and (3) for `(ω, k, p, q)`: the coordinate
projections and coordinate exponentials lie in `W^{k,p}(ℝ², ω)`, and `∂_x` maps into
`W^{k-1,q}(ℝ², ω)` as a surjective bounded linear operator. -/
def AdmissibleWeightedSobolev (ω : ℝ × ℝ → ℝ) (k : ℕ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] : Prop :=
  InSmoothSobolevCore ω k p (fun z => z.1) ∧
    InSmoothSobolevCore ω k p (fun z => Real.exp z.1) ∧
    InSmoothSobolevCore ω k p (fun z => z.2) ∧
    InSmoothSobolevCore ω k p (fun z => Real.exp z.2) ∧
    ∃ T : weightedSobolevSpace ω k p →L[ℝ] weightedSobolevSpace ω (k - 1) q,
      ExtendsPartialX ω k p q T ∧ Function.Surjective T

/-- There exist a measurable, everywhere strictly positive weight `ω : ℝ × ℝ → ℝ` and integers
`k, p, q ≥ 1` such that `(x, y) ↦ x`, `(x, y) ↦ exp x`, `(x, y) ↦ y`, and `(x, y) ↦ exp y` all
belong to `W^{k,p}(ℝ², ω)` and `T(v) = ∂_x v` defines a surjective bounded linear operator from
`W^{k,p}(ℝ², ω)` onto `W^{k-1,q}(ℝ², ω)`. -/
theorem main :
    ∃ (ω : ℝ × ℝ → ℝ) (k p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q),
      1 ≤ k ∧ Measurable ω ∧ (∀ z : ℝ × ℝ, 0 < ω z) ∧
        @AdmissibleWeightedSobolev ω k (p : ℝ≥0∞) (q : ℝ≥0∞)
          ⟨Nat.one_le_cast.mpr hp⟩ ⟨Nat.one_le_cast.mpr hq⟩ := by
  sorry

end OMA.S_mo_139806
