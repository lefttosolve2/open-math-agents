import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Two-term asymptotic expansion for the Dirichlet kernel norm

Source https://mathoverflow.net/questions/334791
Credit @deepqntm

The question asks for the displayed two-term expansion for each real exponent
$p>1$. The norm uses Lebesgue measure on $(0,2\pi)$ divided by $2\pi$, as in
the leading constant given in the question. The kernel is the finite cosine
sum, which equals the stated sine quotient away from its removable
singularities. The leading constant uses the integral of $|\sin(t)/t|^p$
over the positive half-line, with sinc continuously extended at zero.

The second coefficient can depend on $p$. The asymptotic parameter runs
through the positive integers by using $N+1$ for the degree.
-/

namespace OMA.S_mo_334791

open Filter MeasureTheory
open scoped Asymptotics BigOperators ENNReal

noncomputable def dirichletKernel (n : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 n, Real.cos ((k : ℝ) * t)

noncomputable def normalizedMeasure : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Set.Ioo 0 (2 * Real.pi))

noncomputable def kernelNorm (p : ℝ) (n : ℕ) : ℝ :=
  lpNorm (dirichletKernel n) (ENNReal.ofReal p) normalizedMeasure

noncomputable def leadingCoefficient (p : ℝ) : ℝ :=
  2 / Real.pi ^ (1 / p) * (∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ p) ^ (1 / p)

theorem main :
    ∀ p : ℝ, 1 < p → ∃ c : ℝ,
      (fun N : ℕ =>
        kernelNorm p (N + 1) -
          (leadingCoefficient p * ((N : ℝ) + 1) ^ (1 - 1 / p) +
            c * ((N : ℝ) + 1) ^ (-1 / p))) =O[atTop]
      (fun N : ℕ => ((N : ℝ) + 1) ^ (-1 - 1 / p)) := by
  sorry

end OMA.S_mo_334791

