import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

namespace OMA.S_arxiv_2611_27153

open MeasureTheory Set

/-- Decreasing rearrangement `f*(t) = inf {s : μ {x | s < ‖f x‖₊} ≤ t}` of a function `f : α → 𝕜`
with respect to a measure `μ`. -/
noncomputable def decreasingRearrangement {α 𝕜 : Type*} [MeasurableSpace α] [NormedAddCommGroup 𝕜]
    (μ : Measure α) (f : α → 𝕜) (t : ℝ) : ENNReal :=
  sInf {s : ENNReal | μ {x : α | s < (‖f x‖₊ : ENNReal)} ≤ ENNReal.ofReal t}

/-- Standard `(p, q)`-Lorentz extended quasinorm (equation (1) of `arXiv:2611.27153`):
`(∫_{t > 0} (t^{1/p} f*(t))^q dt / t)^{1/q}`. -/
noncomputable def eLorentzNorm {α 𝕜 : Type*} [MeasurableSpace α] [NormedAddCommGroup 𝕜]
    (μ : Measure α) (p q : ℝ) (f : α → 𝕜) : ENNReal :=
  (∫⁻ t in Ioi (0 : ℝ),
    (ENNReal.ofReal (t ^ (1 / p)) * decreasingRearrangement μ f t) ^ q /
      ENNReal.ofReal t) ^ (1 / q)

/-- A `𝕜`-Banach space `E` is a model of the Lorentz space `L_{p,q}(μ; 𝕜)` if it identifies
`𝕜`-linearly and up to two-sided norm equivalence with the subspace of `μ`-a.e. equivalence classes
`f : α →ₘ[μ] 𝕜` satisfying `eLorentzNorm μ p q f < ⊤`. -/
def IsLorentzSpace {α : Type*} [MeasurableSpace α] (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure α) (p q : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∃ (T : E →ₗ[𝕜] (α →ₘ[μ] 𝕜)) (c C : ℝ), 0 < c ∧ 0 < C ∧ Function.Injective T ∧
    (∀ g : α →ₘ[μ] 𝕜, (∃ x : E, T x = g) ↔ eLorentzNorm μ p q g < ⊤) ∧
    (∀ x : E, ENNReal.ofReal (c * ‖x‖) ≤ eLorentzNorm μ p q (T x) ∧
      eLorentzNorm μ p q (T x) ≤ ENNReal.ofReal (C * ‖x‖))

/-- A `𝕜`-normed space `E` embeds isomorphically into `F` if there exists a bounded `𝕜`-linear map
`T : E →L[𝕜] F` that is bounded below by `c * ‖x‖` for some `c > 0`. -/
def IsomorphicallyEmbeds (𝕜 : Type*) [RCLike 𝕜] (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] : Prop :=
  ∃ (T : E →L[𝕜] F) (c : ℝ), 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖T x‖

/-- A `𝕜`-Banach space `X` admits an `ℓ₁`-finite-dimensional decomposition (`ℓ₁`-FDD) if `X` is
topologically `𝕜`-linearly isomorphic to the `ℓ₁` direct sum `(⨁_{n : ℕ} F n)_{ℓ₁}` of a sequence
of nontrivial finite-dimensional `𝕜`-normed spaces `F n`. -/
def IsL1FDD.{u} (𝕜 : Type*) [RCLike 𝕜] (X : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ (F : ℕ → Type u) (_ : ∀ n, NormedAddCommGroup (F n)) (_ : ∀ n, NormedSpace 𝕜 (F n)),
    (∀ n, FiniteDimensional 𝕜 (F n)) ∧ (∀ n, Nontrivial (F n)) ∧
    Nonempty (X ≃L[𝕜] lp F 1)

/-- Isometric universal property characterizing the completed projective tensor product `E ⊗̂_π F`
of two `𝕜`-Banach spaces `E` and `F` (Ryan, 2002, Theorem 2.9). -/
def IsProjectiveTensor.{u} (𝕜 : Type*) [RCLike 𝕜] (E F P : Type u)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P] : Prop :=
  ∃ ι : E →L[𝕜] F →L[𝕜] P,
    (∀ x y, ‖ι x y‖ ≤ ‖x‖ * ‖y‖) ∧
    ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
      (B : E →L[𝕜] F →L[𝕜] G),
      (∃! L : P →L[𝕜] G, ∀ x y, L (ι x y) = B x y) ∧
      (∀ L : P →L[𝕜] G, (∀ x y, L (ι x y) = B x y) → ‖L‖ ≤ ‖B‖)

/-- Resolution of the nonreflexive `q = 1` Lorentz projective-tensor nonembedding problem of
Ying Xu, Zhiyao Fang, and Qi Liu (`arXiv:2611.27153`, Theorem 3.8 and Remark 3.10): for every
scalar field `𝕜` satisfying `[RCLike 𝕜]` (`ℝ` or `ℂ`), every `1 < p < ∞`, every `𝕜`-Banach space
`X` with an `ℓ₁`-FDD, and every nontrivial `𝕜`-Banach space `Y`, the completed projective tensor
product `ℓ_{p,1}(𝕜) ⊗̂_π Y` does not isomorphically embed into `L_{p,1}((0, 1); 𝕜) ⊗̂_π X`. -/
theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (p : ℝ), 1 < p →
      ∀ (A B X Y P Q : Type)
        [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
        [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
        [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
        [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]
        [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q],
        IsLorentzSpace 𝕜 (Measure.count : Measure ℕ) p 1 A →
        IsLorentzSpace 𝕜 (volume.restrict (Ioo (0 : ℝ) 1)) p 1 B →
        IsL1FDD 𝕜 X → [Nontrivial Y] →
        IsProjectiveTensor 𝕜 A Y P → IsProjectiveTensor 𝕜 B X Q →
        ¬ IsomorphicallyEmbeds 𝕜 P Q := by
  sorry

end OMA.S_arxiv_2611_27153
