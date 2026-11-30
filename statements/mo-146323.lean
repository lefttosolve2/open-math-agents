import Mathlib

/-!
# Iterated logarithm law for autoregressive residual products

MathOverflow 146323 asks whether every finite-order autoregression with independent
standard Gaussian innovations has a positive finite almost-sure limsup for each lag.
The first (r) states supply the initial history, so innovation (i) drives state (r+i).
https://mathoverflow.net/questions/146323
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

namespace OMA.S_mo_146323

def predictor {Ω : Type*} {r : ℕ} (a : Fin r → ℝ) (X : ℕ → Ω → ℝ)
    (i : ℕ) (ω : Ω) : ℝ :=
  ∑ j : Fin r, a j * X (r + i - (j.val + 1)) ω

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (r : ℕ) (_ : 0 < r) (a : Fin r → ℝ) (X ε : ℕ → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      (∀ i, Measurable (ε i)) →
      iIndepFun ε P →
      (∀ i, HasLaw (ε i) (gaussianReal 0 1) P) →
      (∀ i ω, X (r + i) ω = predictor a X i ω + ε i ω) →
      ∀ k : Fin r, ∃ c : ℝ, 0 < c ∧
        ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦
          (((∑ i ∈ Finset.range n,
              (X (r + i) ω - predictor a X i ω) * X (r + i - (k.val + 1)) ω) /
            Real.sqrt ((n : ℝ) * Real.log (Real.log n)) : ℝ) : EReal)) atTop = (c : EReal) := by
  sorry

end OMA.S_mo_146323
