import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Holder

open Filter MeasureTheory Set

namespace OMA.S_mo_396520

/-- Weak spatial gradient on `ℝ^d`: `g = ∇u` in the distributional sense against `C_c^∞(ℝ^d)`. -/
def IsWeakGrad {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Integrable u ∧ Integrable g ∧
    ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        ∀ i : Fin d,
          ∫ x, u x * fderiv ℝ ψ x (EuclideanSpace.single i 1) = -∫ x, g x i * ψ x

/-- Logarithmic gradient `∇ log u(x) = (u(x))⁻¹ • ∇u(x)` for a positive density `u`. -/
noncomputable def gradLog {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (gu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (u x)⁻¹ • gu x

/-- Admissible test functions `φ ∈ C(ℝ^d × [0, ∞)) ∩ C^{2,1}(ℝ^d × (0, ∞))` with spatial support
contained in a single compact set `K ⊆ ℝ^d` for all `t ≥ 0`. -/
def IsAdmissibleTest (d : ℕ) (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ univ) ∧
    (∀ s > 0, ContDiff ℝ 2 (φ s)) ∧
    (∀ x, DifferentiableOn ℝ (fun s => φ s x) (Ioi 0)) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) => deriv (fun s => φ s p.2) p.1)
      (Ioi 0 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) => fderiv ℝ (φ p.1) p.2)
      (Ioi 0 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) => iteratedFDeriv ℝ 2 (φ p.1) p.2)
      (Ioi 0 ×ˢ univ) ∧
    ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ ∀ t ≥ 0, tsupport (φ t) ⊆ K

/-- Boundedness of the distributional time derivative `∂_s ρ` in the dual of `H_0^{1,1}(B × I)`
for every bounded open `B ⊆ ℝ^d` and compactly contained open interval `I = (a, c) ⊂ (0, ∞)`. -/
def HasBoundedTimeDerivDual {d : ℕ} (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (B : Set (EuclideanSpace ℝ (Fin d))), IsOpen B → Bornology.IsBounded B →
    ∀ a c : ℝ, 0 < a → a < c →
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry v) →
          tsupport (Function.uncurry v) ⊆ Ioo a c ×ˢ B →
            |∫ s in Ioo a c, ∫ x in B, ρ s x * deriv (fun r => v r x) s| ≤
              M * ∫ s in Ioo a c, ∫ x in B, (|v s x| + ‖gradient (v s) x‖)

/-- Let `ρ : ℝ^d × [0, ∞) → (0, ∞)` be a Hölder-continuous family of probability densities with
`ρ_t ∈ W^{1,1}(ℝ^d)` for a.e. `t > 0`, solving the weak Fokker-Planck equation (1) for a symmetric
positive definite matrix `A` and a `C^1` drift `b : ℝ^d → ℝ^d`, with bounded distributional `∂_s ρ`
in `(H_0^{1,1}(B × I))^*` and `‖ρ_ε - ρ_0‖_{L^1(ℝ^d)} → 0` as `ε → 0⁺`. For any smooth positive
probability density `R ∈ C^∞(ℝ^d)` satisfying the stated `L^2(ρ)` integrability conditions, does
the relative entropy dissipation identity (1') hold for all `t > 0`? -/
theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (gradRho : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (A : Matrix (Fin d) (Fin d) ℝ)
      (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (R : EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ t ≥ 0, ∀ x, 0 < ρ t x) →
    (∀ t ≥ 0, Integrable (ρ t) ∧ ∫ x, ρ t x = 1) →
    (∃ (α C : NNReal), 0 < α ∧ HolderOnWith C α (Function.uncurry ρ) (Ici 0 ×ˢ univ)) →
    (∀ᵐ t ∂(volume.restrict (Ioi 0)), IsWeakGrad (ρ t) (gradRho t)) →
    A.PosDef →
    ContDiff ℝ 1 b →
    (∀ t > 0, ∀ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsAdmissibleTest d φ →
      Tendsto
        (fun ε : ℝ =>
          ∫ s in Ioc ε t, ∫ x,
            (deriv (fun r => φ r x) s -
              inner ℝ (Matrix.toEuclideanLin A (gradLog (ρ s) (gradRho s) x) + b x)
                (gradient (φ s) x)) * ρ s x)
        (nhdsWithin 0 (Ioi 0))
        (nhds ((∫ x, φ t x * ρ t x) - ∫ x, φ 0 x * ρ 0 x))) →
    ContDiff ℝ (⊤ : ℕ∞) R →
    (∀ x, 0 < R x) →
    (Integrable R ∧ ∫ x, R x = 1) →
    (∀ t ≥ 0, IntegrableOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ‖b p.2‖ ^ 2 * ρ p.1 p.2)
      (Ioc 0 t ×ˢ univ)) →
    (∀ t ≥ 0, IntegrableOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ‖gradRho p.1 p.2‖ ^ 2 / ρ p.1 p.2)
      (Ioc 0 t ×ˢ univ)) →
    (∀ t ≥ 0, Integrable (fun x => |Real.log (ρ t x)| ^ 2 * ρ t x)) →
    (∀ t ≥ 0, Integrable (fun x => |Real.log (R x)| ^ 2 * ρ t x)) →
    (∀ t ≥ 0, IntegrableOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        ‖gradient (fun y => Real.log (R y)) p.2‖ ^ 2 * ρ p.1 p.2)
      (Ioc 0 t ×ˢ univ)) →
    HasBoundedTimeDerivDual ρ →
    Tendsto (fun ε : ℝ => ∫ x, |ρ ε x - ρ 0 x|) (nhdsWithin 0 (Ioi 0)) (nhds 0) →
    ∀ t > 0,
      (∫ x, Real.log (ρ t x / R x) * ρ t x) - (∫ x, Real.log (ρ 0 x / R x) * ρ 0 x) =
        -∫ s in Ioc 0 t, ∫ x,
          inner ℝ (Matrix.toEuclideanLin A (gradLog (ρ s) (gradRho s) x) + b x)
            (gradLog (ρ s) (gradRho s) x - gradient (fun y => Real.log (R y)) x) *
              ρ s x := by
  sorry

end OMA.S_mo_396520
