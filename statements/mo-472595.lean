import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Stability of Holder constants of frozen Ito stochastic integrals

Source: https://mathoverflow.net/questions/472595
Author: Akira, 2024-06-04

Fix `T ∈ (0, ∞)` and let `𝕋 = [0, T]`. Let `σ : 𝕋 × ℝ^d → ℝ^d ⊗ ℝ^m` be measurable and set
`a_t(x) := σ_t(x) σ_t(x)^T`. Assume there exist constants `C > 0` and `0 < β < 1` such that for all
`t ∈ 𝕋` and `x, y ∈ ℝ^d`,
  `(1 / C) |y|^2 ≤ ⟨a_t(x) y, y⟩ ≤ C |y|^2`   and   `|σ_t(x) - σ_t(y)| ≤ C |x - y|^β`.
Let `(B_t, t ≥ 0)` be an `m`-dimensional Brownian motion with respect to an admissible filtration
`𝔽 = (ℱ_t, t ≥ 0)` on a probability space `(Ω, 𝒜, ℙ)`, and let `X_0 : Ω → ℝ^d` be an
`ℱ_0`-measurable random variable admitting a probability density function `ℓ_0` in the bounded
Holder space `C^α_b(ℝ^d)` for some `α ∈ (0, β)`. Define the frozen Ito process
  `X_t := X_0 + ∫_0^t σ(s, X_0) dB_s`   for `t ∈ 𝕋`,
and denote by `ℓ_t` the probability density function of `X_t`. The question asks whether
  `sup_{t ∈ 𝕋} sup_{x, y ∈ ℝ^d, 0 < |x - y| ≤ 1} |ℓ_t(x) - ℓ_t(y)| / |x - y|^α < ∞`.

Notes on formalization:
- `ℝ^d` and `ℝ^m` are `EuclideanSpace ℝ (Fin d)` and `EuclideanSpace ℝ (Fin m)` with `d, m ≥ 1`,
  and `ℝ^d ⊗ ℝ^m` is `Matrix (Fin d) (Fin m) ℝ` with its canonical Euclidean (Frobenius) norm.
- The Ito stochastic integral `∫_0^t σ(s, X_0) dB_s` is defined canonically as the `L^2(ℙ)` limit
  of elementary Ito integrals of bounded simple `𝔽`-adapted processes converging to
  `(s, ω) ↦ σ(s, X_0(ω))` in `L^2((0, t) × Ω, Leb ⊗ ℙ)`.
- Since a probability density function is unique up to Lebesgue-null modification, the conclusion
  states the existence of versions `(ℓ_t)_{t ∈ 𝕋}` of the densities of `(X_t)_{t ∈ 𝕋}` (with
  `ℓ_0` at `t = 0`) whose uniform `α`-Holder seminorm over `t ∈ [0, T]` and `0 < |x - y| ≤ 1` is
  finite (evaluated in `ℝ≥0∞` to avoid `sSup` truncation on `ℝ`).
-/

namespace OMA.S_mo_472595

open MeasureTheory

universe u

/-- Product Borel measurable space on `Matrix (Fin d) (Fin m) ℝ`. -/
instance instMatrixMeasurableSpace {d m : ℕ} : MeasurableSpace (Matrix (Fin d) (Fin m) ℝ) :=
  MeasurableSpace.pi

/-- Euclidean (Frobenius) norm on `ℝ^d ⊗ ℝ^m ≅ Matrix (Fin d) (Fin m) ℝ`. -/
noncomputable def frobNorm {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin m, (M i j) ^ 2)

/-- Diffusion matrix `a = σ σ^T : Matrix (Fin d) (Fin d) ℝ`. -/
def diffMatrix {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  M * M.transpose

/-- Action of a `d × m` real matrix on `EuclideanSpace ℝ (Fin m)` yielding a vector in
`EuclideanSpace ℝ (Fin d)`. -/
def matApply {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (M.mulVec v.ofLp)

/-- An admissible filtration `𝔽 = (ℱ_t)_{t ≥ 0}` on `(Ω, 𝒜, ℙ)`: an increasing, right-continuous
family of sub-σ-algebras of `𝒜` such that `ℱ_0` contains all `ℙ`-null sets of `𝒜`. -/
def IsAdmissibleFiltration {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : ℝ → MeasurableSpace Ω) : Prop :=
  (∀ t : ℝ, 0 ≤ t → F t ≤ mΩ) ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t → F s ≤ F t) ∧
  (∀ t : ℝ, 0 ≤ t → (⨅ u : { u : ℝ // t < u }, F u.1) ≤ F t) ∧
  (∀ A : Set Ω, MeasurableSet A → P A = 0 → @MeasurableSet Ω (F 0) A)

/-- Standard `m`-dimensional centered Gaussian density with variance `v > 0`. -/
noncomputable def stdGaussianDensity (m : ℕ) (v : ℝ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (2 * Real.pi * v) ^ (-(m : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * v))

/-- An `m`-dimensional `𝔽`-Brownian motion `(B_t)_{t ≥ 0}` on `(Ω, 𝒜, ℙ)`: starts at `0` a.s.,
is `𝔽`-adapted, has a.s. continuous paths on `[0, ∞)`, and for all `0 ≤ s < t` has increment
`B_t - B_s` independent of `ℱ_s` with centered Gaussian law `N(0, (t - s) I_m)`. -/
def IsFiltrationBrownianMotion {Ω : Type u} (m : ℕ) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : ℝ → MeasurableSpace Ω)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ᵐ ω ∂P, B 0 ω = 0) ∧
  (∀ t : ℝ, 0 ≤ t → @Measurable Ω (EuclideanSpace ℝ (Fin m)) (F t) inferInstance (B t)) ∧
  (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ => B t ω) (Set.Ici 0)) ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t →
    ∀ A : Set Ω, @MeasurableSet Ω (F s) A →
    ∀ E : Set (EuclideanSpace ℝ (Fin m)), MeasurableSet E →
      P (A ∩ (fun ω => B t ω - B s ω) ⁻¹' E) =
        P A * P ((fun ω => B t ω - B s ω) ⁻¹' E)) ∧
  (∀ s t : ℝ, 0 ≤ s → s < t →
    ∀ E : Set (EuclideanSpace ℝ (Fin m)), MeasurableSet E →
      P ((fun ω => B t ω - B s ω) ⁻¹' E) =
        ∫⁻ z in E, ENNReal.ofReal (stdGaussianDensity m (t - s) z) ∂volume)

/-- A bounded simple `𝔽`-adapted `(d × m)`-matrix-valued process on `[0, t]`. -/
structure SimpleAdaptedProcess {Ω : Type u} (d m : ℕ)
    (F : ℝ → MeasurableSpace Ω) (t : ℝ) where
  n : ℕ
  pts : Fin (n + 1) → ℝ
  pts_zero : pts 0 = 0
  pts_last : pts (Fin.last n) = t
  pts_mono : Monotone pts
  val : Fin n → Ω → Matrix (Fin d) (Fin m) ℝ
  adapted : ∀ k : Fin n,
    @Measurable Ω (Matrix (Fin d) (Fin m) ℝ) (F (pts k.castSucc)) inferInstance (val k)
  bounded : ∀ k : Fin n, ∃ M : ℝ, ∀ ω : Ω, frobNorm (val k ω) ≤ M

/-- Pointwise evaluation of a simple adapted process on `[0, t]`. -/
noncomputable def SimpleAdaptedProcess.evalAt {Ω : Type u} {d m : ℕ}
    {F : ℝ → MeasurableSpace Ω} {t : ℝ} (S : SimpleAdaptedProcess d m F t)
    (s : ℝ) (ω : Ω) : Matrix (Fin d) (Fin m) ℝ :=
  open scoped Classical in
  ∑ k : Fin S.n, if S.pts k.castSucc ≤ s ∧ s < S.pts k.succ then S.val k ω else 0

/-- Elementary Ito integral `∑_{k < n} Φ_k (B_{t_{k+1}} - B_{t_k})` of a simple adapted process. -/
def SimpleAdaptedProcess.itoSum {Ω : Type u} {d m : ℕ}
    {F : ℝ → MeasurableSpace Ω} {t : ℝ} (S : SimpleAdaptedProcess d m F t)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin S.n, matApply (S.val k ω) (B (S.pts k.succ) ω - B (S.pts k.castSucc) ω)

/-- Canonical `L^2` Ito stochastic integral `I = ∫_0^t H_s dB_s` on `[0, t]`. -/
def IsItoIntegral {Ω : Type u} {d m : ℕ} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : ℝ → MeasurableSpace Ω)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin m))
    (H : ℝ → Ω → Matrix (Fin d) (Fin m) ℝ) (t : ℝ)
    (I : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  Measurable I ∧
  ∃ S : ℕ → SimpleAdaptedProcess d m F t,
    Filter.Tendsto
      (fun k : ℕ => ∫⁻ ω, (∫⁻ s in Set.Ico 0 t,
        ENNReal.ofReal (frobNorm ((S k).evalAt s ω - H s ω) ^ 2) ∂volume) ∂P)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun k : ℕ => ∫⁻ ω, ENNReal.ofReal (‖(S k).itoSum B ω - I ω‖ ^ 2) ∂P)
      Filter.atTop (nhds 0)

/-- `ℓ : ℝ^d → ℝ` is a probability density function (p.d.f.) of `Y : Ω → ℝ^d` under `ℙ`. -/
def IsPDF {Ω : Type u} {d : ℕ} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → EuclideanSpace ℝ (Fin d)) (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  AEMeasurable Y P ∧
  (∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ ℓ x) ∧
  Measurable ℓ ∧
  ∀ E : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet E →
    P (Y ⁻¹' E) = ∫⁻ x in E, ENNReal.ofReal (ℓ x) ∂volume

/-- Membership in the bounded `α`-Holder space `C^α_b(ℝ^d)`: globally bounded and uniformly
`α`-Holder continuous on pairs with `0 < |x - y| ≤ 1`. -/
def MemHolderBounded {d : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ M) ∧
  (∃ L : ℝ, 0 ≤ L ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    0 < ‖x - y‖ → ‖x - y‖ ≤ 1 → |f x - f y| / ‖x - y‖ ^ α ≤ L)

theorem main :
    ∀ (T : ℝ), 0 < T →
    ∀ (d m : ℕ), 0 < d → 0 < m →
    ∀ (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ),
      Measurable (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) => σ p.1.1 p.2) →
    ∀ (C β : ℝ), 0 < C → 0 < β → β < 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : EuclideanSpace ℝ (Fin d),
        (1 / C) * ‖y‖ ^ 2 ≤ inner ℝ (matApply (diffMatrix (σ t x)) y) y ∧
        inner ℝ (matApply (diffMatrix (σ t x)) y) y ≤ C * ‖y‖ ^ 2) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : EuclideanSpace ℝ (Fin d),
        frobNorm (σ t x - σ t y) ≤ C * ‖x - y‖ ^ β) →
    ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω),
      @IsProbabilityMeasure Ω mΩ P →
    ∀ (F : ℝ → MeasurableSpace Ω), IsAdmissibleFiltration P F →
    ∀ (B : ℝ → Ω → EuclideanSpace ℝ (Fin m)), IsFiltrationBrownianMotion m P F B →
    ∀ (X₀ : Ω → EuclideanSpace ℝ (Fin d)),
      @Measurable Ω (EuclideanSpace ℝ (Fin d)) (F 0) inferInstance X₀ →
    ∀ (ℓ₀ : EuclideanSpace ℝ (Fin d) → ℝ), IsPDF P X₀ ℓ₀ →
    ∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∃ I : Ω → EuclideanSpace ℝ (Fin d),
        IsItoIntegral P F B (fun s ω => σ s (X₀ ω)) t I ∧
        ∀ᵐ ω ∂P, X t ω = X₀ ω + I ω) →
    ∀ (α : ℝ), 0 < α → α < β → MemHolderBounded α ℓ₀ →
      ∃ ℓ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ℓ 0 = ℓ₀ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, IsPDF P (X t) (ℓ t)) ∧
        (⨆ t ∈ Set.Icc (0 : ℝ) T,
          ⨆ x : EuclideanSpace ℝ (Fin d),
            ⨆ y : EuclideanSpace ℝ (Fin d),
              ⨆ (_ : 0 < ‖x - y‖ ∧ ‖x - y‖ ≤ 1),
                ENNReal.ofReal (|ℓ t x - ℓ t y| / ‖x - y‖ ^ α)) < ⊤ := by
  sorry

end OMA.S_mo_472595
