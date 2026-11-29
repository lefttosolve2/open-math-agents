import Mathlib

/-!
# The Borel sum associated with OEIS A117231

Source: https://oeis.org/A117231
Credit: @francescog91

The order of the Borel transform follows Finch, *Errata and Addenda to Mathematical
Constants*, §6.11 (https://arxiv.org/abs/2001.00578): the nth term has degree
2n and is divided by (2n)!. The integral at zero is an improper integral.
-/

namespace OMA.S_oeis_a117231

open Filter MeasureTheory
open scoped Topology

/-- The Borel transform of the term with index `n + 1` at `t`. -/
noncomputable def borelTerm (n : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n + 2) * (2 * (n + 1) : ℝ) ^ (2 * n + 1) * t ^ (2 * (n + 1)) /
    ((2 * (n + 1)).factorial : ℝ)

/-- The Laplace integral of the analytically continued Borel transform equals the
improper integral of `cos (log x / x) / x` from zero to one. -/
theorem main :
    ∃ B : ℝ → ℝ,
      (∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioo (-r) r, HasSum (fun n => borelTerm n t) (B t)) ∧
      (∀ t : ℝ, 0 ≤ t → AnalyticAt ℝ B t) ∧
      IntegrableOn (fun t => Real.exp (-t) * B t) (Set.Ioi 0) ∧
      Tendsto (fun a : ℝ => ∫ x in a..1, Real.cos (Real.log x / x) / x)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * B t)) := by
  sorry

end OMA.S_oeis_a117231
