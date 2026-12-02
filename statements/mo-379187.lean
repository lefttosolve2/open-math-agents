import Mathlib

/-!
# A counterexample to energy-space existence for Dirichlet wave data

Ali's question asks whether for every smooth bounded domain, positive time T
and boundary datum in L∞(0,T; H¹(∂Ω)), the homogeneous wave equation with zero
initial data has a unique solution in C¹_t L²_x ∩ C_t H¹_x with the stated
normal-trace bound. We state the negative answer by exhibiting admissible
boundary data on the smooth domain Ω = (0,1), T = 2, for which **even a
continuous H¹ path with the prescribed Dirichlet trace does not exist**.
Every solution in the question would provide such a path, irrespective of
the wave equation, initial conditions or normal derivative.

We use the standard one-dimensional realization of H¹(0,1) by the left
endpoint value of its absolutely continuous representative and its weak
derivative in L²(0,1). The inverse is the primitive below. The product norm
induces the Sobolev topology: if u(x) = c + ∫₀ˣ v, then ‖u‖₂ ≤ |c| + ‖v‖₂
and |c| ≤ ‖u‖₂ + ‖v‖₂ by Cauchy–Schwarz on the unit interval.
The boundary has two points, so its H¹ space is ℝ × ℝ. Boundary equality
is required only for almost every time, as appropriate for L∞ data.

Source: https://mathoverflow.net/questions/379187
Sobolev coordinates: H. Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations*, Theorem 8.2 and Remark 7.
-/

namespace OMA.S_mo_379187

open MeasureTheory

/-- Spatial Lebesgue measure on the unit interval. -/
noncomputable def spaceMeasure : Measure ℝ := volume.restrict (Set.Ioo 0 1)

/-- Coordinates (u(0), u') of an interval Sobolev function. -/
abbrev IntervalH1 := ℝ × Lp ℝ 2 spaceMeasure

/-- The absolutely continuous representative at x ∈ [0,1]. -/
noncomputable def representative (h : IntervalH1) (x : ℝ) : ℝ :=
  h.1 + ∫ s in Set.Ioc 0 x, h.2 s ∂spaceMeasure

/-- Dirichlet trace at the two boundary points. -/
noncomputable def trace (h : IntervalH1) : ℝ × ℝ :=
  (representative h 0, representative h 1)

/-- There are bounded boundary data, zero near the initial time, for which
even the continuous-in-H¹ Dirichlet trace requirement cannot hold. -/
theorem main :
    ∃ g : ℝ → ℝ × ℝ, MemLp g ⊤ (volume.restrict (Set.Ioo 0 2)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, g t = 0) ∧
      ¬ ∃ u : ℝ → IntervalH1, ContinuousOn u (Set.Ioo 0 2) ∧
        ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 2), trace (u t) = g t := by
  sorry

end OMA.S_mo_379187
