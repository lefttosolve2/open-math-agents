import Mathlib

/-!
# Burgers equation with a twist: A study on rotational-form equations

Source: https://arxiv.org/abs/2510.02761
Credit: @SirMacke

Adam Larios, *Burgers equation with a twist: A study on rotational-form equations*
(arXiv:2510.02761, 2025). Abstract: "Global well-posedness for the original 3D NSE and 2D KSE
remains a challenging open problem". Section 1: "proving global well-posedness of the 2D KSE
(without smallness restrictions on the initial data or domain size) is a long-standing open
problem".

Setting of the paper (Section 2): the periodic box `𝕋ⁿ = ℝⁿ / (2πℤ)ⁿ`. Periodic functions on
`𝕋ⁿ` are encoded as functions on `ℝⁿ` that are `2π`-periodic in each coordinate.

* 3D NSE (paper, eq. (NSE)): `∂ₜu + (u·∇)u + ∇p = ν Δu + f`, `∇·u = 0`, with `ν > 0`.
* `n`-dimensional KSE in vector form (paper, eq. (KSE)): `∂ₜu + (u·∇)u + λ Δu + Δ²u = 0`,
  with `λ ≥ 0` the dimensionless (anti-diffusion) parameter. The domain size is absorbed into `λ`,
  so "no restriction on the domain size" means every `λ ≥ 0`.

Modelling choices (standard reading):
* "Global well-posedness" is read in the classical sense of the Clay problem: for every smooth
  periodic initial datum (divergence-free for the NSE) there is a solution that is smooth on
  `ℝⁿ × [0, ∞)` and periodic in space, and it is unique on `ℝⁿ × [0, ∞)` among such solutions.
  (Values at times `t < 0` are irrelevant and are not constrained.)
* The NSE is unforced (`f = 0`), as in Clay's formulation (B) of the Navier–Stokes problem on
  the torus; the KSE (KSE) carries no force in the paper.
* The open problem as stated is the conjunction of the two global well-posedness questions.
-/

namespace OMA.S_arxiv_2510_02761

open ContDiff Set InnerProductSpace
open scoped Laplacian

/-- A function on `ℝⁿ` is `2π`-periodic in each coordinate, i.e. it is a function on the
torus `𝕋ⁿ = ℝⁿ / (2πℤ)ⁿ`. -/
def IsTorusPeriodic {n : ℕ} {α : Type} (f : EuclideanSpace ℝ (Fin n) → α) : Prop :=
  ∀ x i, f (x + EuclideanSpace.single i (2 * Real.pi)) = f x

/-- The divergence `∇·v`, the trace of the Jacobian. -/
noncomputable def divergence {n : ℕ} (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin n))

/-- `(v, p)` is a global smooth `2π`-periodic solution on `ℝ³ × [0, ∞)` of the unforced
3D Navier–Stokes equations with viscosity `ν` and initial velocity `u₀`. -/
structure IsNSESolution (ν : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  /-- `∂ₜv + (v·∇)v + ∇p = ν Δv`. -/
  pde : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) + gradient (p · t) x =
      ν • Δ (v · t) x
  /-- `∇·v = 0`. -/
  div_free : ∀ x, ∀ t ≥ 0, divergence (v · t) x = 0
  /-- `v(x, 0) = u₀(x)`. -/
  initial : ∀ x, v x 0 = u₀ x
  /-- `v` is smooth on `ℝ³ × [0, ∞)`. -/
  velocity_smooth : ContDiffOn ℝ ∞ (Function.uncurry v) (univ ×ˢ Ici 0)
  /-- `p` is smooth on `ℝ³ × [0, ∞)`. -/
  pressure_smooth : ContDiffOn ℝ ∞ (Function.uncurry p) (univ ×ˢ Ici 0)
  /-- `v` is periodic in space. -/
  velocity_periodic : ∀ t ≥ 0, IsTorusPeriodic (v · t)
  /-- `p` is periodic in space. -/
  pressure_periodic : ∀ t ≥ 0, IsTorusPeriodic (p · t)

/-- `u` is a global smooth `2π`-periodic solution on `ℝ² × [0, ∞)` of the 2D
Kuramoto–Sivashinsky equation in vector form `∂ₜu + (u·∇)u + λ Δu + Δ²u = 0` with initial
datum `u₀`. -/
structure IsKSESolution (lam : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- `∂ₜu + (u·∇)u + λ Δu + Δ²u = 0`. -/
  pde : ∀ x, ∀ t ≥ 0,
    derivWithin (u x ·) (Ici 0) t + fderiv ℝ (u · t) x (u x t) + lam • Δ (u · t) x +
      Δ (Δ (u · t)) x = 0
  /-- `u(x, 0) = u₀(x)`. -/
  initial : ∀ x, u x 0 = u₀ x
  /-- `u` is smooth on `ℝ² × [0, ∞)`. -/
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ici 0)
  /-- `u` is periodic in space. -/
  periodic : ∀ t ≥ 0, IsTorusPeriodic (u · t)

/-- Global well-posedness of the 3D NSE on `𝕋³`: for every `ν > 0` and every smooth,
divergence-free, periodic `u₀`, a global smooth solution exists and its velocity is unique
for `t ≥ 0`. -/
def NSEGloballyWellPosed : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    ContDiff ℝ ∞ u₀ → (∀ x, divergence u₀ x = 0) → IsTorusPeriodic u₀ →
      (∃ v p, IsNSESolution ν u₀ v p) ∧
      ∀ v₁ p₁ v₂ p₂, IsNSESolution ν u₀ v₁ p₁ → IsNSESolution ν u₀ v₂ p₂ →
        ∀ x, ∀ t ≥ 0, v₁ x t = v₂ x t

/-- Global well-posedness of the 2D KSE on `𝕋²`: for every `λ ≥ 0` and every smooth periodic
`u₀`, a global smooth solution exists and is unique for `t ≥ 0`. -/
def KSEGloballyWellPosed : Prop :=
  ∀ lam : ℝ, 0 ≤ lam → ∀ u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
    ContDiff ℝ ∞ u₀ → IsTorusPeriodic u₀ →
      (∃ u, IsKSESolution lam u₀ u) ∧
      ∀ u₁ u₂, IsKSESolution lam u₀ u₁ → IsKSESolution lam u₀ u₂ →
        ∀ x, ∀ t ≥ 0, u₁ x t = u₂ x t

/-- The open problem of arXiv:2510.02761: global well-posedness of the 3D Navier–Stokes
equations and of the 2D Kuramoto–Sivashinsky equations. -/
theorem main : NSEGloballyWellPosed ∧ KSEGloballyWellPosed := by
  sorry

end OMA.S_arxiv_2510_02761
