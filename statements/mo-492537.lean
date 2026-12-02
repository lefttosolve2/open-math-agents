import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Series expansion on Wasserstein space

Source: https://mathoverflow.net/questions/492537, by mnmn1993.
Credit: @lzhzju

We take the derivative in (1) at the variable law, as indicated by the source's
discussion of differentiating the choice of joint law. We take the proposed
rate in (2) with p = 2, the distance specified in the question.
Finite-dimensional real inner product spaces model Euclidean spaces in any dimension.
-/

namespace OMA.S_mo_492537

open MeasureTheory

variable (E : Type) [NormedAddCommGroup E] [MeasurableSpace E]

structure Law where
  measure : Measure E
  probability : IsProbabilityMeasure measure
  moment : MemLp (id : E → E) 2 measure

variable {E}

structure Plan (μ ν : Law E) where
  measure : Measure (E × E)
  first : MeasurePreserving Prod.fst measure μ.measure
  second : MeasurePreserving Prod.snd measure ν.measure

variable {μ ν : Law E}

noncomputable def cost (π : Plan μ ν) : ℝ :=
  Real.sqrt (∫ q, ‖q.2 - q.1‖ ^ 2 ∂π.measure)

noncomputable def w₂ (μ ν : Law E) : ℝ :=
  sInf (Set.range (fun π : Plan μ ν => cost π))

variable [InnerProductSpace ℝ E]

noncomputable def firstTerm (a : E → E) (π : Plan μ ν) : ℝ :=
  ∫ q, inner ℝ (a q.1) (q.2 - q.1) ∂π.measure

/-- The lift has Fréchet derivative H ↦ E⟨a(X),H⟩. Writing the estimate
in terms of the joint law of (X,X+H) lets the perturbation vary over all
square-integrable random variables, including perturbations using fresh randomness. -/
def HasLionsDerivative (F : Law E → ℝ) (μ : Law E) (a : E → E) : Prop :=
  MemLp a 2 μ.measure ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (ν : Law E) (π : Plan μ ν), cost π < δ →
      |F ν - F μ - firstTerm a π| ≤ ε * cost π

/-- A field is evaluated only at probability measures with finite second moment.
Taking its law argument as a measure lets us pass an affine pushforward directly. -/
noncomputable def remainder (A : Measure E → E → E) (π : Plan μ ν) : ℝ :=
  ∫ q, (∫ t in (0 : ℝ)..1,
    inner ℝ (A (π.measure.map (fun z => z.1 + t • (z.2 - z.1)))
      (q.1 + t • (q.2 - q.1)) - A μ.measure q.1) (q.2 - q.1)) ∂π.measure

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V] (F : Law V → ℝ) (A : Measure V → V → V),
      (∀ η, HasLionsDerivative F η (A η.measure)) →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ (η ξ : Law V) (x y : V),
        ‖A η.measure x - A ξ.measure y‖ ≤ K * (w₂ η ξ + ‖x - y‖)) →
      ∀ μ₀ : Law V,
      (∀ (ν : Law V) (π : Plan μ₀ ν),
        F ν - F μ₀ = firstTerm (A μ₀.measure) π + remainder A π) →
      ∃ P : (ν : Law V) → Plan μ₀ ν,
        (∀ η, HasLionsDerivative (fun ν => firstTerm (A μ₀.measure) (P ν)) η (A μ₀.measure)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ν, w₂ μ₀ ν < δ →
          |firstTerm (A μ₀.measure) (P ν)| < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ν, w₂ μ₀ ν < δ →
          |remainder A (P ν)| ≤ ε * w₂ μ₀ ν) := by
  sorry

end OMA.S_mo_492537
