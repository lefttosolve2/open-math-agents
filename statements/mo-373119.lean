import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Sharp Itô isometry by orthonormal development
Source: https://mathoverflow.net/questions/373119

Use the Levi-Civita martingale integral on a nonexplosive Brownian
manifold. In an orthonormal horizontal lift U it is, by definition,
the Euclidean Itô integral against the anti-development of the covector
α pulled back by U. For the Brownian anti-development theorem see Hsu,
Characterization of Brownian motion on manifolds through integration
by parts, Proposition 5.1, https://sites.math.northwestern.edu/~ehsu/Characterize.pdf.

X indexes points of the manifold, ν is their expected occupation measure.
S is time × lifted sample space with predictable measure μ, π evaluates
the position, and T x is the tangent space. I is Euclidean integration on
the lift with terminal law measured using P. Its usual square-integrable
isometry is the stochastic input. We prove integrability of the pulled-back
covector from its intrinsic energy and the intrinsic formula with C = 1.
No global frame on the manifold or injectivity of π is required.
-/

open MeasureTheory

namespace OMA.S_mo_373119

theorem main : ∀ {X S Ω E : Type} [MeasurableSpace X] [MeasurableSpace S]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : X → Type) [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
    (μ : Measure S) (ν : Measure X) (P : Measure Ω)
    (π : S → X) (U : ∀ s, E ≃ₗᵢ[ℝ] T (π s)) (α : ∀ x, T x →L[ℝ] ℝ)
    (I : (S → E →L[ℝ] ℝ) → Ω → ℝ),
    MeasurePreserving π μ ν →
    (∀ g, MemLp g 2 μ → (∫ ω, I g ω ^ 2 ∂P) = ∫ s, ‖g s‖ ^ 2 ∂μ) →
    MemLp (fun x => ‖α x‖) 2 ν →
    let β := fun s => (α (π s)).comp (U s : E →L[ℝ] T (π s))
    AEStronglyMeasurable β μ →
    MemLp β 2 μ ∧ (∫ ω, I β ω ^ 2 ∂P) = ∫ x, ‖α x‖ ^ 2 ∂ν := by
  sorry

end OMA.S_mo_373119
