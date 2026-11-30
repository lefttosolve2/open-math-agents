import Mathlib

/-!
# Uniform Bingham regularization error

Takeshi Fukao and Takahito Kashiwabara, *H²-regularity for stationary and
non-stationary Bingham problems with perfect slip boundary condition*,
the squared gradient error bound in the proof of Proposition 2.2(ii).
https://arxiv.org/abs/2404.18333

The velocity test space carries the gradient inner product of Vσ.
The field G is the gradient, with the Euclidean norm on matrix entries
giving the Frobenius norm. The regularized and original variational
inequalities imply a squared error at most ε times the L¹ norm of g.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace OMA.S_arxiv_2404_18333

theorem main : ∀ {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (μ : Measure X) (d : ℕ)
    (G : V →ₗ[ℝ] X → EuclideanSpace ℝ (Fin d × Fin d))
    (g : X → ℝ) (f : V →ₗ[ℝ] ℝ) (ε : ℝ) (hε : 0 < ε)
    (hg : 0 ≤ᵐ[μ] g) (hgi : Integrable g μ)
    (hj : ∀ v, Integrable (fun x => g x * ‖G v x‖) μ)
    (hje : ∀ v, Integrable (fun x => g x * Real.sqrt (‖G v x‖ ^ 2 + ε ^ 2)) μ)
    (u uε : V)
    (hu : ∀ v, f (v - u) ≤ ⟪u, v - u⟫_ℝ +
      (∫ x, g x * ‖G v x‖ ∂μ) - (∫ x, g x * ‖G u x‖ ∂μ))
    (hue : ∀ v, f (v - uε) ≤ ⟪uε, v - uε⟫_ℝ +
      (∫ x, g x * Real.sqrt (‖G v x‖ ^ 2 + ε ^ 2) ∂μ) -
      (∫ x, g x * Real.sqrt (‖G uε x‖ ^ 2 + ε ^ 2) ∂μ)),
    ‖u - uε‖ ^ 2 ≤ ε * (∫ x, |g x| ∂μ) := by
  sorry

end OMA.S_arxiv_2404_18333
