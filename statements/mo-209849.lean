import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# When do marginal assumptions give dimension-free tails for maxima?

Source: https://mathoverflow.net/questions/209849
Credit: Roy Han (question), @siddsg7 (fixed-law dichotomy).
See also statement proposal #165645 for the variance-only question.

Fix ANY integrable marginal μ. Take all finite processes with every
coordinate distributed as μ, with no restrictions on dependence. Any such
process is represented by its joint law ν on real vectors.

* If μ is essentially bounded above by b, then the centered maximum has
  tail at most min(1, (b - mean μ) / t). For t at least b - mean μ one
  can use the sharper μ(-∞, b-t), so every polynomial lower-tail bound
  transfers, including for unbounded non-Gaussian variables.
* Otherwise there is a fixed positive probability of deviations beyond
  arbitrarily large thresholds, even if we allow any choice of center.
  The entire one-dimensional law is held fixed, so all its available
  moments are held fixed too. In particular, take any unbounded-above
  non-Gaussian law of variance at most one with all moments finite.

Thus the existence of any vanishing uniform tail over these couplings
is equivalent to an essential upper bound. No joint regularity such as
the log-Sobolev condition mentioned in the source discussion is assumed.
-/
namespace OMA.S_mo_209849
open MeasureTheory Set
noncomputable section

def peak {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

def Same {n : ℕ} (μ : Measure ℝ) (ν : Measure (Fin n → ℝ)) : Prop :=
  ∀ i : Fin n, ν.map (fun x => x i) = μ

def Claim : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ → Integrable id μ →
    (∀ (n : ℕ) [NeZero n] (ν : Measure (Fin n → ℝ)), IsProbabilityMeasure ν →
      Same μ ν → Integrable peak ν ∧
      ∀ b : ℝ, (∀ᵐ x ∂μ, x ≤ b) → ∀ t : ℝ, 0 < t →
        let p := ν.real {x | t < |peak x - ∫ y, peak y ∂ν|}
        let d := b - ∫ x, x ∂μ
        p ≤ min 1 (d / t) ∧ (d ≤ t → p ≤ μ.real (Iio (b - t)))) ∧
    ((¬ ∃ b : ℝ, ∀ᵐ x ∂μ, x ≤ b) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t →
        ∃ (n : ℕ) (_ : NeZero n) (ν : Measure (Fin n → ℝ)),
          IsProbabilityMeasure ν ∧ Same μ ν ∧ Integrable peak ν ∧
          ∀ c : ℝ, ε ≤ ν.real {x | t < |peak x - c|})

theorem main : Claim := by
  sorry
end
end OMA.S_mo_209849
