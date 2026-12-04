import Mathlib

/-!
# Integral curves of rational vector fields and approximations

Source: https://mathoverflow.net/questions/378363
Credit: @King-ty

The vector field is represented by complex polynomials `p` and `q`.  Initial
slopes at the left endpoint are one-sided derivatives; the differential
equation for an integral trajectory is imposed at positive times.
-/

namespace OMA.S_mo_378363

open Filter Topology
open scoped Topology

noncomputable section

/-- The rational function `p / q`, with Lean's total division at its poles. -/
def rat (p q : Polynomial ℂ) (z : ℂ) : ℂ := p.eval z / q.eval z

/-- `u` is a pole of exact order `m` of the rational function `p / q`. -/
def PoleOfOrder (p q : Polynomial ℂ) (u : ℂ) (m : ℕ) : Prop :=
  0 < m ∧ p.eval u ≠ 0 ∧
    ∃ r : Polynomial ℂ,
      q = (Polynomial.X - Polynomial.C u) ^ m * r ∧ r.eval u ≠ 0

/-- An analytic curve on a right half-open interval `[0,T)`. -/
def AnalyticLocalCurve (γ : ℝ → ℂ) (T : ℝ) : Prop :=
  0 < T ∧ AnalyticOn ℝ γ (Set.Ico 0 T)

/-- A local analytic curve at a regular nonzero point, with the prescribed initial slope. -/
def RegularLocalCurve (p q : Polynomial ℂ) (u : ℂ) (γ : ℝ → ℂ) : Prop :=
  ∃ T : ℝ, AnalyticLocalCurve γ T ∧ γ 0 = u ∧
    HasDerivWithinAt γ (rat p q u) (Set.Ici 0) 0

/-- The `m+1` local curves at a pole, including the limiting residue condition
and all rotations of the initial direction by multiples of `2π/(m+1)`. -/
def PoleLocalCurves (p q : Polynomial ℂ) (u : ℂ) (m : ℕ)
    (γ : Fin (m + 1) → ℝ → ℂ) : Prop :=
  ∃ (L w : ℂ) (T : ℝ),
    Filter.Tendsto (fun z : ℂ => rat p q z * (z - u) ^ m) (𝓝[≠] u) (𝓝 L) ∧
    (∀ j, AnalyticLocalCurve (γ j) T) ∧
    (∀ j, γ j 0 = u) ∧
    (∀ j, HasDerivWithinAt (γ j)
      (Complex.exp (((2 * Real.pi * (j : ℝ) / (m + 1) : ℝ) : ℂ) * Complex.I) * w)
      (Set.Ici 0) 0) ∧
    w ^ (m + 1) = L

/-- A local integral trajectory of the rational vector field starting at `u`. -/
def IntegralTrajectory (p q : Polynomial ℂ) (u : ℂ) (γ : ℝ → ℂ) : Prop :=
  ∃ T : ℝ, AnalyticLocalCurve γ T ∧ γ 0 = u ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt γ (rat p q (γ t)) t

/-- A separatrix at a pole: an integral trajectory satisfying the limiting
initial-direction equation from the source. -/
def Separatrix (p q : Polynomial ℂ) (u : ℂ) (m : ℕ) (γ : ℝ → ℂ) : Prop :=
  IntegralTrajectory p q u γ ∧
    ∃ L w : ℂ,
      Filter.Tendsto (fun z : ℂ => rat p q z * (z - u) ^ m) (𝓝[≠] u) (𝓝 L) ∧
      HasDerivWithinAt γ w (Set.Ici 0) 0 ∧ w ^ (m + 1) = L

theorem main : ∀ (p q : Polynomial ℂ)
    (γ : ℂ → ℝ → ℂ)
    (σ : ∀ (u : ℂ) (m : ℕ), Fin (m + 1) → ℝ → ℂ)
    (hγ : ∀ u, q.eval u ≠ 0 → p.eval u ≠ 0 → RegularLocalCurve p q u (γ u))
    (hσ : ∀ u m, PoleOfOrder p q u m → PoleLocalCurves p q u m (σ u m))
    (M : Set ℂ) (hM : IsClosed M)
    (hMγ : ∀ u, u ∈ M → q.eval u ≠ 0 → p.eval u ≠ 0 → Set.range (γ u) ⊆ M)
    (hMσ : ∀ u m, u ∈ M → PoleOfOrder p q u m →
      ∀ j, Set.range (σ u m j) ⊆ M),
    (∀ u, u ∈ M → q.eval u ≠ 0 → p.eval u ≠ 0 →
      ∀ δ, IntegralTrajectory p q u δ → Set.range δ ⊆ M) ∧
    (∀ u m, u ∈ M → PoleOfOrder p q u m →
      ∀ δ, Separatrix p q u m δ → Set.range δ ⊆ M) := by
  sorry

end

end OMA.S_mo_378363
