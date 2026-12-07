import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Does the Girsanov density have a maximizing path?

Source: https://mathoverflow.net/questions/362919 (2020).
The question asks about the path functional with a prescribed starting point and a free
endpoint. We answer its existence question negatively, already on continuously
differentiable paths and for drifts depending only on time. On these paths integration
against the path is ordinary integration against its velocity. For a continuous
deterministic drift of positive energy the density takes every positive real value.
The constant drift one gives the counterexample for every positive time horizon.
-/

namespace OMA.S_mo_362919

/-- The pathwise exponential in the question, for a time-dependent deterministic drift. -/
noncomputable def density (T : ℝ) (h z : ℝ → ℝ) : ℝ :=
  Real.exp ((∫ t in (0 : ℝ)..T, h t * deriv z t) -
      (∫ t in (0 : ℝ)..T, (h t) ^ 2) / 2)

/-- Values over continuously differentiable paths starting at the origin. -/
def values (T : ℝ) (h : ℝ → ℝ) : Set ℝ :=
  {r | ∃ z : ℝ → ℝ, z 0 = 0 ∧ ContDiff ℝ 1 z ∧ density T h z = r}

theorem main : ∀ T : ℝ, 0 < T →
    (∀ h : ℝ → ℝ, Continuous h → 0 < (∫ t in (0 : ℝ)..T, (h t) ^ 2) →
      values T h = Set.Ioi 0) ∧ ¬ BddAbove (values T (fun _ => 1)) := by
  sorry

end OMA.S_mo_362919
