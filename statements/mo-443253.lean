import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Linear elliptic problems: Are gradient estimates preserved after perturbation?

Source: https://mathoverflow.net/questions/443253

Consider the Dirichlet problem `-div(A ∇u) = f` in `Ω`, `u = 0` on `∂Ω` on a bounded connected
smooth domain `Ω ⊂ ℝ³`, where `A ∈ C^α(Ω̄)` (for `0 < α < 1`) is a symmetric uniformly positive
definite matrix field (`A(x) ξ · ξ > c_A |ξ|²` for all `x ∈ Ω` and `ξ ≠ 0` with `c_A > 0`) and
`f ∈ L^∞(Ω)`, together with the perturbed Dirichlet problem `-div((A + δ B) ∇v) = f` in `Ω`,
`v = 0` on `∂Ω` for `δ > 0` and symmetric `B ∈ C^α(Ω̄)`. This file asks whether an a priori
gradient bound `‖∇u‖_{L^∞(Ω)} ≤ C_u(C_P, |Ω|, c_A, ‖f‖_{L^∞(Ω)})` implies, for sufficiently small
`δ > 0` (below a positive threshold depending on the same a priori parameters and not on
`‖A‖_{C^α(Ω̄)}`), a corresponding gradient bound
`‖∇v‖_{L^∞(Ω)} ≤ C_v(C_P, |Ω|, c_A, ‖f‖_{L^∞(Ω)}, δ, ‖B‖_{C^α(Ω̄)})`, where `C_P` is a Poincare
inequality constant for `Ω`.
-/

namespace OMA.S_mo_443253

open scoped ENNReal

/-- Euclidean three-space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Real `3 × 3` matrices. -/
abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- Smoothness order `C^∞`. -/
abbrev SmoothOrder : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Standard orthonormal basis vector `e_i` of `ℝ³`. -/
noncomputable def stdBasis (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- Partial derivative `∂_i w(x)` along `e_i`. -/
noncomputable def partialDeriv (w : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ w x (stdBasis i)

/-- Euclidean gradient vector `∇w(x) ∈ ℝ³`. -/
noncomputable def gradVec (w : E3 → ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 => partialDeriv w i x)

/-- Entrywise maximum norm of a `3 × 3` matrix. -/
def matMaxNorm (M : Mat3) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 3 × Fin 3 => |M p.1 p.2|)

/-- A bounded connected non-empty `C^∞` domain `Ω ⊂ ℝ³`. -/
def IsSmoothDomain (Ω : Set E3) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
  ∀ x₀ ∈ frontier Ω, ∃ (U : Set E3) (φ : E3 → ℝ),
    IsOpen U ∧ x₀ ∈ U ∧ ContDiff ℝ SmoothOrder φ ∧ fderiv ℝ φ x₀ ≠ 0 ∧
    Ω ∩ U = { x ∈ U | φ x < 0 } ∧ frontier Ω ∩ U = { x ∈ U | φ x = 0 }

/-- Lebesgue volume `|Ω|` of `Ω ⊂ ℝ³`. -/
noncomputable def domainVol (Ω : Set E3) : ℝ :=
  (MeasureTheory.volume Ω).toReal

/-- `C_P > 0` is an `L²` Dirichlet Poincare inequality constant on `Ω`:
`‖w‖_{L²(Ω)} ≤ C_P ‖∇w‖_{L²(Ω)}` for all `C¹` functions vanishing on `∂Ω`. -/
def IsPoincareConstant (Ω : Set E3) (C_P : ℝ) : Prop :=
  0 < C_P ∧
  ∀ w : E3 → ℝ, ContDiff ℝ 1 w → (∀ x ∈ frontier Ω, w x = 0) →
    ∫ x in Ω, (w x) ^ 2 ≤ C_P ^ 2 * ∫ x in Ω, ‖gradVec w x‖ ^ 2

/-- Symmetry of a matrix-valued field on `Ω̄`. -/
def IsSymmetricOn (Ω : Set E3) (M : E3 → Mat3) : Prop :=
  ∀ x ∈ closure Ω, (M x).IsSymm

/-- Membership `M ∈ C^α(Ω̄)` of a matrix-valued field on `Ω̄`. -/
def IsHolderOn (Ω : Set E3) (α : ℝ) (M : E3 → Mat3) : Prop :=
  (∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x ∈ closure Ω, matMaxNorm (M x) ≤ K₀) ∧
  (∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
    matMaxNorm (M x - M y) ≤ K₁ * dist x y ^ α)

/-- The `C^α(Ω̄)` norm `sup_{x ∈ Ω̄} ‖M(x)‖ + sup_{x ≠ y ∈ Ω̄} ‖M(x) - M(y)‖ / |x - y|^α`. -/
noncomputable def holderNorm (Ω : Set E3) (α : ℝ) (M : E3 → Mat3) : ℝ :=
  sSup { r : ℝ | ∃ x ∈ closure Ω, r = matMaxNorm (M x) } +
  sSup { r : ℝ | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω, x ≠ y ∧
    r = matMaxNorm (M x - M y) / dist x y ^ α }

/-- Uniform positive definiteness `M(x) ξ · ξ > c |ξ|²` for all `x ∈ Ω` and `ξ ≠ 0`. -/
def IsEllipticOn (Ω : Set E3) (c : ℝ) (M : E3 → Mat3) : Prop :=
  ∀ x ∈ Ω, ∀ ξ : E3, ξ ≠ 0 →
    c * ‖ξ‖ ^ 2 < ∑ i : Fin 3, ∑ j : Fin 3, M x i j * ξ i * ξ j

/-- Essential supremum norm `‖f‖_{L^∞(Ω)}`. -/
noncomputable def linftyNorm (Ω : Set E3) (f : E3 → ℝ) : ℝ :=
  (MeasureTheory.eLpNorm f ⊤ (MeasureTheory.volume.restrict Ω)).toReal

/-- Essential supremum gradient norm `‖∇w‖_{L^∞(Ω)}`. -/
noncomputable def gradLinftyNorm (Ω : Set E3) (w : E3 → ℝ) : ℝ :=
  (MeasureTheory.eLpNorm (gradVec w) ⊤ (MeasureTheory.volume.restrict Ω)).toReal

/-- Weak divergence-form Dirichlet solution of `-div(M ∇w) = f` in `Ω`, `w = 0` on `∂Ω`. -/
def IsDirichletSolution (Ω : Set E3) (M : E3 → Mat3) (f w : E3 → ℝ) : Prop :=
  ContinuousOn w (closure Ω) ∧
  DifferentiableOn ℝ w Ω ∧
  ContinuousOn (fun x => fderiv ℝ w x) (closure Ω) ∧
  (∀ x ∈ frontier Ω, w x = 0) ∧
  ∀ φ : E3 → ℝ, ContDiff ℝ SmoothOrder φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, (∑ i : Fin 3, ∑ j : Fin 3,
      partialDeriv φ i x * (M x i j * partialDeriv w j x)) =
    ∫ x in Ω, f x * φ x

/-- Are `L^∞` gradient estimates independent of `‖A‖_{C^α(Ω̄)}` preserved for sufficiently small
`C^α(Ω̄)` symmetric perturbations `A + δ B` of `-div(A ∇u) = f` in `Ω`, `u = 0` on `∂Ω`? -/
theorem main :
    ∀ α : ℝ, 0 < α → α < 1 →
    ∀ C_u : ℝ → ℝ → ℝ → ℝ → ℝ,
    ∃ (δ₀ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (C_v : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ),
      (∀ C_P vol c_A nf nB : ℝ,
        0 < C_P → 0 < vol → 0 < c_A → 0 ≤ nf → 0 ≤ nB →
        0 < δ₀ C_P vol c_A nf nB) ∧
      ∀ (Ω : Set E3) (C_P c_A δ : ℝ) (A B : E3 → Mat3) (f u v : E3 → ℝ),
        IsSmoothDomain Ω →
        IsPoincareConstant Ω C_P →
        0 < c_A →
        IsSymmetricOn Ω A →
        IsHolderOn Ω α A →
        IsEllipticOn Ω c_A A →
        IsSymmetricOn Ω B →
        IsHolderOn Ω α B →
        MeasureTheory.MemLp f ⊤ (MeasureTheory.volume.restrict Ω) →
        0 < δ →
        δ ≤ δ₀ C_P (domainVol Ω) c_A (linftyNorm Ω f) (holderNorm Ω α B) →
        IsEllipticOn Ω (c_A / 2) (fun x => A x + δ • B x) →
        IsDirichletSolution Ω A f u →
        IsDirichletSolution Ω (fun x => A x + δ • B x) f v →
        MeasureTheory.MemLp (gradVec u) ⊤ (MeasureTheory.volume.restrict Ω) →
        MeasureTheory.MemLp (gradVec v) ⊤ (MeasureTheory.volume.restrict Ω) →
        gradLinftyNorm Ω u ≤ C_u C_P (domainVol Ω) c_A (linftyNorm Ω f) →
        gradLinftyNorm Ω v ≤
          C_v C_P (domainVol Ω) c_A (linftyNorm Ω f) δ (holderNorm Ω α B) := by
  sorry

end OMA.S_mo_443253
