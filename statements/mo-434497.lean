import Mathlib

/-!
# Dirichlet problem for the normal integral of Laplace–Beltrami operators

Source: https://mathoverflow.net/questions/434497/
Credit: @treybeathard-jpg

A sufficient setting is a bounded open coordinate domain Ω and a smooth
nonsingular closed tube over its closure, with half-width R > 0. Use H =
H₀¹(Ω) with gradient norm. Writing G for the inverse tangential metric and
J = √det g, one has Δ_z u = div(G ∇u) + ⟪G ∇u, ∇log J⟫. The averaging in z
is unweighted as in the question. The weak equation below uses -L.

Sobolev truncation and locality, and the compact inclusion L² → H⁻¹
(dual Rellich), are supplied by the two interfaces below. The proof derives
coercivity of the principal form, injectivity by testing nested positive
truncations and compactness, then existence by Lax–Milgram and Fredholm.
No smallness bound on the drift is required.
-/

namespace OMA.S_mo_434497

open Set Metric Filter MeasureTheory
open scoped Topology InnerProductSpace

abbrev Chart (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Sobolev calculus in the zero-boundary Hilbert space with gradient norm.
The truncation at k is the positive part of u-k. All pointwise formulas
for representatives, including those for gradients, hold almost everywhere. -/
structure DirichletSpace {n : ℕ} (μ : Measure (Chart n))
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  val : H → Chart n → ℝ
  grad : H → Chart n → Chart n
  val_zero : ∀ᵐ x ∂μ, val 0 x = 0
  val_neg : ∀ u, ∀ᵐ x ∂μ, val (-u) x = -val u x
  faithful : ∀ u, (∀ᵐ x ∂μ, val u x = 0) → u = 0
  square : ∀ u, Integrable (fun x => ‖grad u x‖ ^ 2) μ
  energy : ∀ u, ∫ x, ‖grad u x‖ ^ 2 ∂μ = ‖u‖ ^ 2
  locality : ∀ u k, ∀ᵐ x ∂μ, val u x = k → grad u x = 0
  cut : H → ℝ → H
  cut_val : ∀ u k, 0 ≤ k → ∀ᵐ x ∂μ, val (cut u k) x = max (val u x - k) 0
  cut_grad : ∀ u k, 0 ≤ k → ∀ᵐ x ∂μ,
    grad (cut u k) x = if k < val u x then grad u x else 0

/-- G is the inverse metric matrix, and density is the Jacobian
√det(g). The tube has half-width R. -/
structure Tube (n : ℕ) where
  R : ℝ
  G : ℝ → Chart n → Chart n →L[ℝ] Chart n
  density : ℝ → Chart n → ℝ

noncomputable def principal {n : ℕ} (P : Tube n) (x ξ η : Chart n) :=
  ∫ z in -P.R..P.R, ⟪P.G z x ξ, η⟫_ℝ

noncomputable def drift {n : ℕ} (P : Tube n) (x ξ : Chart n) :=
  ∫ z in -P.R..P.R, ⟪P.G z x ξ, gradient (fun y => Real.log (P.density z y)) x⟫_ℝ

/-- Analytic data of a regular tube over the base domain.
J is the compact inclusion from L² to H⁻¹. D is the bounded first-order
map to L². A is the bounded principal bilinear form. -/
structure WeakForm {n : ℕ} {μ : Measure (Chart n)} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Tube n) (V : DirichletSpace μ H) where
  A : H →L[ℝ] H →L[ℝ] ℝ
  D : H →L[ℝ] Lp ℝ 2 μ
  J : Lp ℝ 2 μ →L[ℝ] H →L[ℝ] ℝ
  compact : IsCompactOperator J
  A_apply : ∀ u v, A u v = ∫ x, principal P x (V.grad u x) (V.grad v x) ∂μ
  D_apply : ∀ u, ∀ᵐ x ∂μ, D u x = drift P x (V.grad u x)
  J_apply : ∀ f v, J f v = ∫ x, f x * V.val v x ∂μ
  integrable_x : ∀ u, Integrable (fun x => principal P x (V.grad u x) (V.grad u x)) μ
  integrable_z : ∀ᵐ x ∂μ, ∀ ξ : Chart n,
    IntervalIntegrable (fun z => ⟪P.G z x ξ, ξ⟫_ℝ) volume (-P.R) P.R

/-- Unique weak solvability for every dual load. Use the negative of the
prescribed load for L rather than -L. -/
theorem main :
    ∀ {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (Ω : Set (Chart n)) (P : Tube n)
      (V : DirichletSpace (volume.restrict Ω) H) (_W : WeakForm P V),
      0 < P.R →
      (∃ a : ℝ, 0 < a ∧ ∀ᵐ x ∂(volume.restrict Ω),
        ∀ z ∈ Icc (-P.R) P.R, ∀ ξ : Chart n, a * ‖ξ‖ ^ 2 ≤ ⟪P.G z x ξ, ξ⟫_ℝ) →
      ∀ F : H →L[ℝ] ℝ, ∃! u : H, ∀ v : H,
        (∫ x in Ω, principal P x (V.grad u x) (V.grad v x)) -
        (∫ x in Ω, drift P x (V.grad u x) * V.val v x) = F v := by
  sorry

end OMA.S_mo_434497
