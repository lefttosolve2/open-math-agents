import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Source: https://mathoverflow.net/questions/508600

For a finite horizon and a fixed forward window, take the two terms
in (3) to be the expectations of the window peak and the current
squared norm. Under integrability, bounded sample peaks, and continuity
of the excess of these two expectations, an additive bound can always
be chosen continuous, nondecreasing and constant after the horizon.
It can start at zero exactly when the first window's peak equals the
initial squared norm almost surely. In that case the multiplicative
coefficient can be identically one. The formulation uses the squared
norm process directly, so the criterion does not depend on how that
process was constructed.
-/
namespace OMA.S_mo_508600

open MeasureTheory Set

noncomputable def peak {Ω : Type*} (z : ℝ → Ω → ℝ) (δ t : ℝ) (w : Ω) : ℝ :=
  sSup ((fun s => z s w) '' Icc t (t + δ))

noncomputable def excess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : ℝ → Ω → ℝ) (δ t : ℝ) : ℝ :=
  (∫ w, peak z δ t w ∂μ) - ∫ w, z t w ∂μ

def TailConstant (T : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ t ≥ T, b t = b T

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : ℝ → Ω → ℝ) (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hz : ∀ t ∈ Icc 0 T, Integrable (z t) μ)
    (hp : ∀ t ∈ Icc 0 T, Integrable (peak z δ t) μ)
    (hb : ∀ t ∈ Icc 0 T, ∀ᵐ w ∂μ, BddAbove ((fun s => z s w) '' Icc t (t + δ)))
    (hc : ContinuousOn (excess μ z δ) (Icc 0 T)),
    (∃ b : ℝ → ℝ, Continuous b ∧ Monotone b ∧ (∀ t, 0 ≤ b t) ∧
      TailConstant T b ∧ (∀ t ∈ Icc 0 T, excess μ z δ t ≤ b t) ∧
      ((b 0 = 0) ↔ (z 0 =ᵐ[μ] peak z δ 0))) ∧
    (∀ a b : ℝ → ℝ, a 0 = 1 → b 0 = 0 →
      (∀ t ∈ Icc 0 T, (∫ w, peak z δ t w ∂μ) ≤
        a t * (∫ w, z t w ∂μ) + b t) → z 0 =ᵐ[μ] peak z δ 0) := by
  sorry

end OMA.S_mo_508600
