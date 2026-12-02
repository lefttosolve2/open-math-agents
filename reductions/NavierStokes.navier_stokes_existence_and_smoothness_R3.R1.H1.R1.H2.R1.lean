import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1.R1.H2.R1 of step NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Spatial Translation and Parabolic Leray Scaling Normalization for 3D Navier–Stokes Local Theory

Reduces `NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1.R1.H2` from arbitrary nonzero
divergence-free Schwartz initial data `u₀ : ℝ³ → ℝ³` to unit-speed origin-normalized data
`‖u₀ 0‖ = 1`:

1. `H1` constructs for every nonzero Schwartz divergence-free `u₀` a normalized datum `u'` with
   `‖u' 0‖ = 1` via spatial translation `x ↦ x + x₀` (moving a nonzero point `x₀` to `0`) followed
   by Leray's parabolic rescaling `u'(x) = λ • u₀(λ • x + x₀)` (`λ = ‖u₀ x₀‖⁻¹ > 0`), and
   transports both global finite-energy solutions and finite-time blow-up strong solutions back
   to `u₀`.
2. `H2` is the narrowed Leray–Kato local theory alternative restricted to initial data satisfying
   `‖u₀ 0‖ = 1`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian ENNReal

/-- Spatial translation and parabolic Leray scaling normalize any nonzero Schwartz divergence-free
datum `u₀` to `‖u' 0‖ = 1`, preserving both global solutions and finite-time blow-up alternatives. -/
def H1 : Prop :=
  let LocalBlowup (u₀ : ℝ³ → ℝ³) : Prop :=
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
      ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ → (∃ x : ℝ³, u₀ x ≠ 0) →
    ∃ u' : ℝ³ → ℝ³, InitialVelocityConditionDecay u' ∧ ‖u' 0‖ = 1 ∧
      ((∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u' 0 v p) →
        ∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 v p) ∧
      (LocalBlowup u' → LocalBlowup u₀)

/-- Leray–Kato local existence/blow-up alternative restricted to origin-normalized unit-speed
initial data `‖u₀ 0‖ = 1`. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ → ‖u₀ 0‖ = 1 →
    (∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 v p) ∨
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
      ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1.H2 := by
  intro h1 h2 u₀ hu₀ hne
  dsimp only [H1] at h1
  obtain ⟨u', hu', hnorm, hglob, hloc⟩ := h1 u₀ hu₀ hne
  exact (h2 u' hu' hnorm).imp hglob hloc

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1_H2_R1
