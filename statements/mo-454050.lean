import Mathlib.Probability.Process.Predictable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
/-!
# Progressive mild solutions and versions of the two convolutions

Source: https://mathoverflow.net/questions/454050
Answer and formalization by @siddsg7.

Read both Lipschitz inequalities with ≤ and the second with G on
both sides of the difference. Assume the usual joint measurability
of the coefficients and square integrable initial data. Growth and
spatial Lipschitz bounds by themselves do not imply measurability
in time: one could take a bounded nonmeasurable function of time alone.

Write K(t,s,x) = S(t−s)F(s,x) on 0 ≤ s ≤ t with any measurable
extension, e.g. S((t−s)⁺)F(s,x). This is measurable by strong
continuity and contractivity. Let A(t) = S(t)u₀, a progressive process
by adaptedness and continuity. Let W u denote the stochastic convolution,
initially any representative at each fixed time.

The deterministic convolution is progressive by parameterized integration.
For the progressive mild solution in the question, u − A − drift u
is itself a progressive version of W u. Arbitrarily chosen timewise
representatives need not be jointly measurable. In fact for arbitrary
admissible progressive input one can also use the unitary dilation of the
contraction semigroup: with S(t)=J*U(t)J the convolution has the version
J*U(t) ∫₀ᵗ U(−s)JG(s,u(s)) dW(s), a continuous adapted process.
The Lean argument for a solution needs no dilation.

Take the predictable existence result cited in the question. It gives
progressive existence immediately. For uniqueness among all progressive
solutions, work in the usual locally bounded second moment class.
Estimates below are the two standard convolution inequalities. On [0,T],
Cauchy–Schwarz in time and contractivity give the first with coefficient
T L_F². Itô isometry and contractivity give the second with coefficient
L_G². One common upper bound suffices. No estimate on the distance of
the solutions is an input. The proof gives equality almost surely at
each time. For continuous versions this implies indistinguishability by
comparison on a countable dense set.
-/

namespace OMA.S_mo_454050
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
variable {Ω H : Type} [m : MeasurableSpace Ω] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H]

abbrev Proc (Ω H : Type) := ℝ≥0 → Ω → H

def drift (K : ℝ≥0 → ℝ → H → H) (u : Proc Ω H) : Proc Ω H :=
  fun t ω => ∫ s in Icc (0:ℝ) (t:ℝ), K t s (u s.toNNReal ω)

def energy (μ : Measure Ω) (u v : Proc Ω H) (t : ℝ≥0) : ℝ :=
  ∫ ω, ‖u t ω - v t ω‖ ^ 2 ∂μ

def Good (μ : Measure Ω) (u : Proc Ω H) : Prop :=
  (∀ t, MemLp (u t) 2 μ) ∧
  ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, (∫ ω, ‖u t ω‖ ^ 2 ∂μ) ≤ M

def Mild (μ : Measure Ω) (A : Proc Ω H) (K : ℝ≥0 → ℝ → H → H)
    (W : Proc Ω H → Proc Ω H) (u : Proc Ω H) : Prop :=
  Good μ u ∧ ∀ t, ∀ᵐ ω ∂μ, u t ω = A t ω + drift K u t ω + W u t ω

def Estimates (μ : Measure Ω) (F : Filtration ℝ≥0 m)
    (K : ℝ≥0 → ℝ → H → H) (W : Proc Ω H → Proc Ω H) : Prop :=
  ∀ T : ℝ≥0, ∃ C : ℝ, 0 < C ∧
    ∀ u v, Good μ u → Good μ v → IsStronglyProgressive F u → IsStronglyProgressive F v →
    ∀ t ≤ T, let B := C * ∫ s in Icc (0:ℝ) (t:ℝ), energy μ u v s.toNNReal
    MemLp (drift K u t) 2 μ ∧ MemLp (W u t) 2 μ ∧
    energy μ (drift K u) (drift K v) t ≤ B ∧ energy μ (W u) (W v) t ≤ B

def Claim : Prop :=
  ∀ {Ω H : Type} [m : MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 m)
    (A : Proc Ω H) (K : ℝ≥0 → ℝ → H → H) (W : Proc Ω H → Proc Ω H),
    IsStronglyProgressive F A → Measurable (fun p : ℝ≥0 × ℝ × H => K p.1 p.2.1 p.2.2) →
    (∀ u, IsStronglyProgressive F u → IsStronglyProgressive F (drift K u)) ∧
    (∀ u, IsStronglyProgressive F u → Mild μ A K W u →
      ∃ v, IsStronglyProgressive F v ∧ ∀ t, v t =ᵐ[μ] W u t) ∧
    (Estimates μ F K W → (∃ u, IsStronglyPredictable F u ∧ Mild μ A K W u) →
      ∃ u, IsStronglyProgressive F u ∧ Mild μ A K W u ∧
      ∀ v, IsStronglyProgressive F v → Mild μ A K W v → ∀ t, u t =ᵐ[μ] v t)

theorem main : Claim := by
  sorry
end
end OMA.S_mo_454050
