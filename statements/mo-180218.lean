import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Conjectural growth rate for ergodic sums of logarithms

Source: https://mathoverflow.net/questions/180218
Credit: @gawydion

For `θ, φ ∈ [0, 1)`, define `Sₙ(θ, φ) = ∑_{k=0}^n log |exp(2πi(kθ + φ)) - 1|`.
The question asks whether for almost every `(θ, φ) ∈ [0, 1)²` (with respect to Lebesgue
measure), there exists a finite positive constant `c = c(θ, φ)` such that
`limsup_{n → ∞} (1 / log n) * Sₙ(θ, φ) = c`.
-/

namespace OMA.S_mo_180218

/-- The ergodic sum `Sₙ(θ, φ) = ∑_{k=0}^n log |exp(2πi(kθ + φ)) - 1|`. -/
noncomputable def ergodicLogSum (n : ℕ) (θ φ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Real.log ‖Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * θ + φ : ℝ) : ℂ)) - 1‖

theorem main :
    ∀ᵐ p : ℝ × ℝ ∂(MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)),
      ∃ c : ℝ, 0 < c ∧
        Filter.limsup
          (fun n : ℕ => ((ergodicLogSum n p.1 p.2 / Real.log (n : ℝ)) : EReal))
          Filter.atTop = (c : EReal) := by
  sorry

end OMA.S_mo_180218
