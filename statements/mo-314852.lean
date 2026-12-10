import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Principal eigenfunctions and the proposed large-deviation rate

Source: https://mathoverflow.net/questions/314852
Credit: @Midvoy

The state space is the open unit interval. The positive forward and adjoint
Dirichlet eigenfunctions are the principal modes in this one-dimensional
problem. Their two normalizations are those of the question.
-/

namespace OMA.S_mo_314852

open Set Filter MeasureTheory
open scoped Topology ContDiff

abbrev domain := Ioo (0 : ℝ) 1
abbrev closureI := Icc (0 : ℝ) 1

/-- Classical weights with simple zeros at the two ends. -/
def Weight (θ : ℝ → ℝ) : Prop :=
  (∀ x ∈ domain, 0 < θ x) ∧ θ 0 = 0 ∧ θ 1 = 0 ∧
    (∃ a > 0, HasDerivWithinAt θ a closureI 0) ∧
    (∃ b < 0, HasDerivWithinAt θ b closureI 1)

structure AdjointMode (θ Φ : ℝ → ℝ) (κ eig : ℝ) (v : ℝ → ℝ) : Prop where
  continuous : ContinuousOn v closureI
  smooth : ContDiffOn ℝ 2 v domain
  left : v 0 = 0
  right : v 1 = 0
  positive : ∀ x ∈ domain, 0 < v x
  equation : ∀ x ∈ domain,
    -κ * θ x * deriv (deriv v) x + θ x * deriv Φ x * deriv v x = eig * v x

structure Eigenpair (θ Φ : ℝ → ℝ) (κ eig : ℝ) (u v : ℝ → ℝ) : Prop where
  fluxContinuous : ContinuousOn (fun x ↦ θ x * u x) closureI
  fluxSmooth : ContDiffOn ℝ 2 (fun x ↦ θ x * u x) domain
  fluxLeft : θ 0 * u 0 = 0
  fluxRight : θ 1 * u 1 = 0
  positive : ∀ x ∈ domain, 0 < u x
  forward : ∀ x ∈ domain,
    -κ * deriv (deriv (fun z ↦ θ z * u z)) x -
      deriv (fun z ↦ θ z * u z * deriv Φ z) x = eig * u x
  adjoint : AdjointMode θ Φ κ eig v
  unitForward : (∫ x in domain, u x) = 1
  unitProduct : (∫ x in domain, u x * v x) = 1

noncomputable def mass (ρ : ℝ → ℝ → ℝ) (κ : ℝ) (s : Set ℝ) : ℝ :=
  ∫ x in domain ∩ s, ρ κ x

/-- The open-set lower and closed-set upper bounds at speed `1/κ`, in
exponential form. Intersecting ambient sets with the state space gives its
relative topology. The slack avoids taking a logarithm of zero mass. -/
def HasRate (ρ : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) : Prop :=
  (∀ G : Set ℝ, IsOpen G → ∀ x ∈ domain ∩ G, ∀ ε > 0,
    ∀ᶠ κ : ℝ in 𝓝[>] 0, Real.exp (-(Φ x + ε) / κ) ≤ mass ρ κ G) ∧
  (∀ F : Set ℝ, IsClosed F → ∀ b : ℝ, (∀ x ∈ domain ∩ F, b ≤ Φ x) →
    ∀ ε > 0, ∀ᶠ κ : ℝ in 𝓝[>] 0, mass ρ κ F ≤ Real.exp (-(b - ε) / κ))

theorem main : ∀ (θ Φ : ℝ → ℝ), Weight θ → ContDiffOn ℝ ∞ Φ closureI →
    ∀ (eig : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
    (∀ κ > 0, Eigenpair θ Φ κ (eig κ) (u κ) (v κ)) →
    HasRate (fun κ x ↦ u κ x * v κ x) Φ := by
  sorry

end OMA.S_mo_314852
