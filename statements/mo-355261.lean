import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Stability of weak solutions to quasilinear parabolic equations

Source: https://mathoverflow.net/questions/355261

Let `1 < p < ∞`, `0 < C₀ ≤ C₁`, `Ω ⊆ ℝⁿ` (`n ≥ 1`) be open, `T > 0`, and let
`A : ℝⁿ → ℝ → ℝⁿ → ℝⁿ` satisfy `A(x, t, ζ) · ζ ≥ C₀ ‖ζ‖^p` and `‖A(x, t, ζ)‖ ≤ C₁ ‖ζ‖^(p - 1)`
without any monotonicity or continuity assumption on `A` (only measurability of
`(x, t) ↦ A(x, t, ∇u(x, t))`). Suppose `u ∈ C⁰((0, T); L²(Ω)) ∩ L^p((0, T); W^{1, p}(Ω))` is a
local weak solution of `u_t - div A(x, t, ∇u) = 0`, and let `Q = U × (t₁, t₂)` be a fixed bounded
open cylinder with `closure U ⊆ Ω` and `0 < t₁ < t₂ < T`.

Does there exist a sequence of smooth nonlinearities `A_k(x, t, ζ)` satisfying the same
`p`-coercivity and `(p - 1)`-growth structure conditions (with uniform structural constants
`0 < C₀' ≤ C₁'` depending only on `p, C₀, C₁`; in the standard homogeneous `p`-Laplace sense,
`A_k` is continuous everywhere, `C^∞` on `{ζ ≠ 0}`, `C^∞` in `(x, t)` for all `ζ`, and globally
`C^∞` whenever `p` is an even positive integer, as `C^∞` regularity at `ζ = 0` is incompatible
with homogeneous order `p - 1` otherwise) such that each cylinder problem
`(u_k)_t - div A_k(x, t, ∇u_k) = 0` on `Q`, `u_k = u` on `∂_p Q`, has a unique weak solution
`u_k`, and `u_k` converges to `u` in `C⁰([t₁, t₂]; L²(U)) ∩ L^p((t₁, t₂); W^{1, p}(U))` on `Q`
(and hence locally on `Q`)?
-/

namespace OMA.S_mo_355261

open MeasureTheory Set Filter

/-- Euclidean `n`-space `ℝⁿ`. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Spatial gradient `∇φ(x)` of `φ : ℝⁿ → ℝ`. -/
noncomputable def gradX {n : ℕ} (φ : Space n → ℝ) (x : Space n) : Space n :=
  WithLp.toLp 2 (fun i => fderiv ℝ φ x (EuclideanSpace.single i 1))

/-- Time derivative `∂_t φ(x, t)` of `φ : ℝⁿ × ℝ → ℝ`. -/
noncomputable def partialT {n : ℕ} (φ : Space n × ℝ → ℝ) (q : Space n × ℝ) : ℝ :=
  fderiv ℝ φ q (0, 1)

/-- Spatial gradient `∇_x φ(x, t)` of `φ : ℝⁿ × ℝ → ℝ`. -/
noncomputable def spatialGrad {n : ℕ} (φ : Space n × ℝ → ℝ) (q : Space n × ℝ) : Space n :=
  WithLp.toLp 2 (fun i => fderiv ℝ φ q (EuclideanSpace.single i 1, 0))

/-- Quasilinear `p`-Laplace structure conditions `A(x, t, ζ) · ζ ≥ C₀ ‖ζ‖^p` and
`‖A(x, t, ζ)‖ ≤ C₁ ‖ζ‖^(p - 1)` on `Ω × (t₁, t₂) × ℝⁿ`. -/
def HasPStructure {n : ℕ} (p C₀ C₁ : ℝ) (Ω : Set (Space n)) (t₁ t₂ : ℝ)
    (A : Space n → ℝ → Space n → Space n) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Ioo t₁ t₂, ∀ ζ : Space n,
    C₀ * ‖ζ‖ ^ p ≤ inner ℝ (A x t ζ) ζ ∧ ‖A x t ζ‖ ≤ C₁ * ‖ζ‖ ^ (p - 1)

/-- Smoothness of a homogeneous `p`-Laplace nonlinearity `A` on `ℝⁿ × ℝ × ℝⁿ`: continuous
everywhere, `C^∞` for `ζ ≠ 0`, `C^∞` in `(x, t)` for each `ζ`, and globally `C^∞` for even `p`. -/
def IsSmoothNonlinearity {n : ℕ} (p : ℝ) (A : Space n → ℝ → Space n → Space n) : Prop :=
  let F : (Space n × ℝ) × Space n → Space n := fun q => A q.1.1 q.1.2 q.2
  Continuous F ∧ ContDiffOn ℝ (⊤ : ℕ∞) F {q | q.2 ≠ 0} ∧
    (∀ ζ : Space n, ContDiff ℝ (⊤ : ℕ∞) (fun xt : Space n × ℝ => A xt.1 xt.2 ζ)) ∧
    (∀ m : ℕ, p = 2 * ((m : ℝ) + 1) → ContDiff ℝ (⊤ : ℕ∞) F)

/-- Membership `u ∈ C⁰(I; L²(Ω))`. -/
def InC0L2 {n : ℕ} (Ω : Set (Space n)) (I : Set ℝ) (u : Space n → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, MemLp (fun x => u x t) 2 (volume.restrict Ω)) ∧
    ∀ t ∈ I, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ I, |s - t| < δ →
      eLpNorm (fun x => u x s - u x t) 2 (volume.restrict Ω) < ENNReal.ofReal ε

/-- Distributional gradient `df = ∇f` on an open set `Ω ⊆ ℝⁿ`. -/
def IsWeakGrad {n : ℕ} (Ω : Set (Space n)) (f : Space n → ℝ) (df : Space n → Space n) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin n, ∫ x in Ω, f x * (gradX φ x).ofLp i = - ∫ x in Ω, (df x).ofLp i * φ x

/-- Membership `(f, df) ∈ W₀^{1, p}(U)` as the `W^{1, p}(U)`-closure of `C_c^∞(U)`. -/
def InW01p {n : ℕ} (p : ℝ) (U : Set (Space n)) (f : Space n → ℝ)
    (df : Space n → Space n) : Prop :=
  MemLp f (ENNReal.ofReal p) (volume.restrict U) ∧
    MemLp df (ENNReal.ofReal p) (volume.restrict U) ∧
    ∀ ε : ℝ, 0 < ε → ∃ φ : Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
        eLpNorm (f - φ) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal ε ∧
        eLpNorm (df - gradX φ) (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal ε

/-- Parabolic Sobolev space `u ∈ L^p((t₁, t₂); W^{1, p}(Ω))` with spatial gradient `du`. -/
def InLpW1p {n : ℕ} (p : ℝ) (Ω : Set (Space n)) (t₁ t₂ : ℝ)
    (u : Space n → ℝ → ℝ) (du : Space n → ℝ → Space n) : Prop :=
  MemLp (Function.uncurry u) (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
    MemLp (Function.uncurry du) (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)), IsWeakGrad Ω (fun x => u x t) (fun x => du x t)

/-- Zero-lateral-trace space `w ∈ L^p((t₁, t₂); W₀^{1, p}(U))` with spatial gradient `dw`. -/
def InLpW01p {n : ℕ} (p : ℝ) (U : Set (Space n)) (t₁ t₂ : ℝ)
    (w : Space n → ℝ → ℝ) (dw : Space n → ℝ → Space n) : Prop :=
  MemLp (Function.uncurry w) (ENNReal.ofReal p) (volume.restrict (U ×ˢ Ioo t₁ t₂)) ∧
    MemLp (Function.uncurry dw) (ENNReal.ofReal p) (volume.restrict (U ×ˢ Ioo t₁ t₂)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)), InW01p p U (fun x => w x t) (fun x => dw x t)

/-- Local weak solution of `u_t - div A(x, t, ∇u) = 0` on `Ω × (t₁, t₂)`. -/
def IsParabolicWeakSol {n : ℕ} (Ω : Set (Space n)) (t₁ t₂ : ℝ)
    (A : Space n → ℝ → Space n → Space n)
    (u : Space n → ℝ → ℝ) (du : Space n → ℝ → Space n) : Prop :=
  AEStronglyMeasurable (fun q : Space n × ℝ => A q.1 q.2 (du q.1 q.2))
      (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
    ∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω ×ˢ Ioo t₁ t₂ →
      ∫ q in Ω ×ˢ Ioo t₁ t₂,
        (- u q.1 q.2 * partialT φ q + inner ℝ (A q.1 q.2 (du q.1 q.2)) (spatialGrad φ q)) = 0

/-- Weak solution of `v_t - div A(x, t, ∇v) = 0` on `Q = U × (t₁, t₂)` agreeing with `(u, du)` on
the parabolic boundary `∂_p Q = (U × {t₁}) ∪ (∂U × (t₁, t₂))`. -/
def IsCylinderDirichletWeakSol {n : ℕ} (p : ℝ) (U : Set (Space n)) (t₁ t₂ : ℝ)
    (A : Space n → ℝ → Space n → Space n)
    (u : Space n → ℝ → ℝ) (du : Space n → ℝ → Space n)
    (v : Space n → ℝ → ℝ) (dv : Space n → ℝ → Space n) : Prop :=
  InC0L2 U (Icc t₁ t₂) v ∧
    InLpW1p p U t₁ t₂ v dv ∧
    IsParabolicWeakSol U t₁ t₂ A v dv ∧
    ((fun x => v x t₁) =ᵐ[volume.restrict U] (fun x => u x t₁)) ∧
    InLpW01p p U t₁ t₂ (fun x t => v x t - u x t) (fun x t => dv x t - du x t)

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (p C₀ C₁ : ℝ), 1 < p → 0 < C₀ → C₀ ≤ C₁ →
    ∃ C₀' C₁' : ℝ, 0 < C₀' ∧ C₀' ≤ C₁' ∧
    ∀ (Ω : Set (Space n)), IsOpen Ω →
    ∀ (T : ℝ), 0 < T →
    ∀ (A : Space n → ℝ → Space n → Space n), HasPStructure p C₀ C₁ Ω 0 T A →
    ∀ (u : Space n → ℝ → ℝ) (du : Space n → ℝ → Space n),
      InC0L2 Ω (Ioo 0 T) u →
      InLpW1p p Ω 0 T u du →
      IsParabolicWeakSol Ω 0 T A u du →
    ∀ (U : Set (Space n)), IsOpen U → U.Nonempty → Bornology.IsBounded U → closure U ⊆ Ω →
    ∀ (t₁ t₂ : ℝ), 0 < t₁ → t₁ < t₂ → t₂ < T →
    ∃ (A_seq : ℕ → Space n → ℝ → Space n → Space n)
      (u_seq : ℕ → Space n → ℝ → ℝ)
      (du_seq : ℕ → Space n → ℝ → Space n),
      (∀ k : ℕ, HasPStructure p C₀' C₁' Ω 0 T (A_seq k) ∧
        IsSmoothNonlinearity p (A_seq k) ∧
        IsCylinderDirichletWeakSol p U t₁ t₂ (A_seq k) u du (u_seq k) (du_seq k) ∧
        ∀ (v : Space n → ℝ → ℝ) (dv : Space n → ℝ → Space n),
          IsCylinderDirichletWeakSol p U t₁ t₂ (A_seq k) u du v dv →
          (∀ t ∈ Icc t₁ t₂, (fun x => v x t) =ᵐ[volume.restrict U] (fun x => u_seq k x t)) ∧
            Function.uncurry dv =ᵐ[volume.restrict (U ×ˢ Ioo t₁ t₂)]
              Function.uncurry (du_seq k)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ t ∈ Icc t₁ t₂,
        eLpNorm (fun x => u_seq k x t - u x t) 2 (volume.restrict U) < ENNReal.ofReal ε) ∧
      Tendsto (fun k : ℕ =>
        eLpNorm (Function.uncurry (fun x t => u_seq k x t - u x t))
          (ENNReal.ofReal p) (volume.restrict (U ×ˢ Ioo t₁ t₂))) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ =>
        eLpNorm (Function.uncurry (fun x t => du_seq k x t - du x t))
          (ENNReal.ofReal p) (volume.restrict (U ×ˢ Ioo t₁ t₂))) atTop (nhds 0) := by
  sorry

end OMA.S_mo_355261
