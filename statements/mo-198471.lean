import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Both rectangular maximal Hilbert transforms
Source: https://mathoverflow.net/questions/198471
Use the one-variable Cotlar inequality as also suggested by
samuelmichelich on the problem board.

Take Ω = ℝ² with Lebesgue measure and I the positive rational cutoffs.
Xⱼ and Yᵢ are the two one-coordinate Hilbert truncations, H is the
second-coordinate principal value, S the first maximal truncation, and
M the second Hardy–Littlewood maximal operator including the absolute
constant in Cotlar's inequality. For 1 < p < ∞ the two-cutoff integral
is continuous in the two positive cutoffs: the truncated product kernel
varies continuously in L^(p') by dominated convergence. Thus countable
suprema compute the full suprema in the question. Use these integral
versions, or any representatives simultaneously equal to them a.e.

Inputs are the one-dimensional bounds lifted by Fubini, commutation
of operators in distinct coordinates, and the one-dimensional Cotlar
inequality, all in a.e. form. Commutation follows on tensor products
and extends by density for each fixed truncation. No iterated maximal
bound is assumed. The proof establishes a common majorant before taking
suprema and deals with the common null set and measurability.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_198471

variable {Ω I : Type}

noncomputable def maximal (f : I → Ω → ℝ) (x : Ω) : ℝ := ⨆ i, |f i x|

theorem main : ∀ {Ω I : Type} [MeasurableSpace Ω] [Countable I] [Nonempty I]
    (μ : Measure Ω) (p : ℝ≥0∞) (C : ℝ≥0)
    (X Y : I → (Ω → ℝ) → Ω → ℝ) (H S M : (Ω → ℝ) → Ω → ℝ),
    1 < p → p < ∞ →
    (∀ g, MemLp g p μ → ∀ i, MemLp (X i g) p μ ∧ MemLp (Y i g) p μ) →
    (∀ g, MemLp g p μ → ∀ i, ∀ᵐ x ∂μ, |X i g x| ≤ S g x) →
    (∀ g, MemLp g p μ → ∀ i, ∀ᵐ x ∂μ, |Y i g x| ≤ M (H g) x + M g x) →
    (∀ f g, (∀ᵐ x ∂μ, |f x| ≤ g x) → ∀ᵐ x ∂μ, M f x ≤ M g x) →
    (∀ g, MemLp g p μ → ∀ i, H (X i g) =ᵐ[μ] X i (H g)) →
    (∀ T ∈ ({H,S,M} : Set ((Ω → ℝ) → Ω → ℝ)), ∀ g, MemLp g p μ →
      MemLp (T g) p μ ∧ eLpNorm (T g) p μ ≤ C * eLpNorm g p μ) →
    ∀ f, MemLp f p μ →
    let R := maximal (fun ij : I × I => Y ij.1 (X ij.2 f))
    let D := maximal (fun i => Y i (X i f))
    MemLp R p μ ∧ MemLp D p μ ∧ eLpNorm D p μ ≤ eLpNorm R p μ ∧
      eLpNorm R p μ ≤ C * (C * (C * eLpNorm f p μ)) + C * (C * eLpNorm f p μ) := by
  sorry

end OMA.S_mo_198471
