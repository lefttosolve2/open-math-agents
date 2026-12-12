import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Basic

/-!
# Convex superlevel sets of the Dirichlet heat kernel
Source: https://mathoverflow.net/questions/267828
Compare Brascamp & Lieb, Theorem 6.1, doi:10.1016/0022-1236(76)90004-5,
cited in the comments.

Fix time t>0 and a bounded convex open Ω. Take μ to be volume
restricted to Ω. Start row n with the free Gaussian at time t/2^n,
which is jointly log-concave since its logarithm is a constant minus
a positive multiple of |x-y|². Repeatedly convolve over Ω, doubling
the time each step. These integrals exist by boundedness for fixed
n. The diagonal K n n tends to the killed heat kernel by the usual
Brownian bridge representation: retaining the dyadic observations
inside Ω tests survival in the limit, since after touching a supporting
plane the path crosses it immediately. This time-slicing convergence
and the Prékopa-Leindler integral inequality are the analytic inputs.

Prove the joint inequality throughout the array, then pass to
superlevel sets in the limit. The result is for sets where the
kernel is at least c. A surface where it equals c need not be convex.
-/

open Filter MeasureTheory Set
open scoped Topology
namespace OMA.S_mo_267828

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def Joint (Ω : Set E) (p : E → E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, ∀ w ∈ Ω, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    p x z ^ a * p y w ^ b ≤ p (a • x + b • y) (a • z + b • w)

theorem main : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    (Ω : Set E) (μ : Measure E) (K : ℕ → ℕ → E → E → ℝ) (p : E → E → ℝ),
    Convex ℝ Ω →
    (∀ (f g h : E → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b = 1 →
      Integrable f μ → Integrable g μ → Integrable h μ →
      (∀ z ∈ Ω, 0 ≤ f z ∧ 0 ≤ g z ∧ 0 ≤ h z) →
      (∀ z ∈ Ω, ∀ w ∈ Ω, f z ^ a * g w ^ b ≤ h (a • z + b • w)) →
      (∫ z, f z ∂μ)^a * (∫ z, g z ∂μ)^b ≤ ∫ z, h z ∂μ) →
    (∀ n, Joint Ω (K n 0)) →
    (∀ n k, ∀ x ∈ Ω, ∀ y ∈ Ω, 0 ≤ K n k x y ∧
      Integrable (fun z => K n k x z * K n k z y) μ ∧
      K n (k+1) x y = ∫ z, K n k x z * K n k z y ∂μ) →
    (∀ x ∈ Ω, ∀ y ∈ Ω, Tendsto (fun n => K n n x y) atTop (𝓝 (p x y))) →
    (∀ n k, Joint Ω (K n k)) ∧ ∀ z ∈ Ω, ∀ c : ℝ, Convex ℝ {x ∈ Ω | c ≤ p x z} := by
  sorry

end OMA.S_mo_267828
