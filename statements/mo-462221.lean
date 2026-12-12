import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-!
# A uniform mountain-pass barrier for the mean-field energy

Question by Elio Li, https://mathoverflow.net/questions/462221
Argument and formalization by @siddsg7.
Paper by Martinazzi and Petrache, https://arxiv.org/abs/1001.5231, §§2–3.

In the volume-one normalization take E to be the source's zero-mean
Sobolev space with its energy norm. Let F u be a representative of 2m u,
b = λ/(2m), a = (2m)²/λ₁. The spectral gap in the question is b a < 1.
For t = ‖u‖ > 0 take v = F u / t. The inputs below are mean zero,
Poincaré and a uniform exponential moment of the normalized direction.
The latter follows immediately from the paper's Adams inequality (3)
by bounding 4m|s| by the Adams quadratic plus a constant. These also
give all the stated integrability facts. One may use representatives
chosen separately for each u. No smooth dependence of F on u is needed.

A strict local minimum in an infinite dimensional space alone would
not justify the crater. Here a uniform Taylor estimate gives a positive
quadratic bound on a whole punctured ball. In particular every path
in the paper, including one with the extra smoothness restriction,
must cross a sphere of uniformly positive energy. The negative endpoint
is supplied by Lemma 3. This answers the geometry question. The full
Palais–Smale hypothesis of the theorem quoted in the question does
not follow from the geometry. The authors instead use Struwe's method
to extract convergent sequences for almost every parameter, followed
by a separate compactness argument.
-/
namespace OMA.S_mo_462221
noncomputable section
open MeasureTheory Real Set

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]

def energy (μ : Measure X) (F : E → X → ℝ) (b : ℝ) (u : E) : ℝ :=
  ‖u‖ ^ 2 / 2 - b * log (∫ x, exp (F u x) ∂μ)

def Moments (μ : Measure X) (F : E → X → ℝ) (a C : ℝ) : Prop :=
  ∀ u, 0 < ‖u‖ → ‖u‖ ≤ 1 → ∃ v : X → ℝ,
    (∀ x, F u x = ‖u‖ * v x) ∧ Integrable v μ ∧ (∫ x, v x ∂μ) = 0 ∧
    Integrable (fun x => v x ^ 2) μ ∧ (∫ x, v x ^ 2 ∂μ) ≤ a ∧
    Integrable (fun x => exp (2 * |v x|)) μ ∧ (∫ x, exp (2 * |v x|) ∂μ) ≤ C ∧
    Integrable (fun x => exp (F u x)) μ

def Claim : Prop :=
  ∀ {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : E → X → ℝ) (a b C : ℝ),
    0 < b → 0 < C → b * a < 1 → Moments μ F a C →
    ∀ w, 0 < ‖w‖ → energy μ F b w ≤ 0 →
      ∃ ρ α : ℝ, 0 < ρ ∧ ρ < ‖w‖ ∧ 0 < α ∧
      (∀ u, 0 < ‖u‖ → ‖u‖ ≤ ρ → (1 - b * a) / 4 * ‖u‖ ^ 2 ≤ energy μ F b u) ∧
      (∀ u, ‖u‖ = ρ → α ≤ energy μ F b u) ∧
      ∀ γ : ℝ → E, ContinuousOn γ (Icc 0 1) → γ 0 = 0 → γ 1 = w →
        ∃ t ∈ Icc (0:ℝ) 1, α ≤ energy μ F b (γ t)

theorem main : Claim := by
  sorry
end
end OMA.S_mo_462221
