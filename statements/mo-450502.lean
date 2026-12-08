import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Process.Adapted

/-!
# Inverse comparison principle for stochastic differential equations

Source: https://mathoverflow.net/questions/450502

Consider two one-dimensional stochastic differential equations driven by a common standard
Brownian motion `W`:
  `dX_t = b^-(t, X_t) dt + a(t, X_t) dW_t`,
  `dY_t = b^+(t, Y_t) dt + a(t, Y_t) dW_t`,
where `b^-`, `b^+`, and `a` are Lipschitz and `b^-(t, x) < b^+(t, x)` pointwise. Let `X` and `Y`
be two arbitrary strong solutions to these equations (with unrestricted initial conditions, so
`X` and `Y` need not be unique). Does the inverse comparison principle
  `P[X_s ≥ Y_s, ∀ 0 ≤ s ≤ t | X_t = z = Y_t] = 1`
hold for (almost) all `t` and `z`?
-/

namespace OMA.S_mo_450502

open MeasureTheory ProbabilityTheory

universe u

/-- `W` is a standard real Brownian motion adapted to the filtration `F` under `P` whose
increments `W t - W s` (`s ≤ t`) are independent of `F s`. -/
def IsFiltrationBrownian {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (F : Filtration NNReal mΩ) (P : Measure Ω) (W : NNReal → Ω → ℝ) : Prop :=
  Adapted F W ∧
    IsBrownianReal W P ∧
    ∀ s t : NNReal, s ≤ t →
      Indep (F s) (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) P

/-- A finite monotone partition `0 = pts 0 ≤ pts 1 ≤ ... ≤ pts steps = t` of `[0, t]`. -/
structure TimePartition (t : NNReal) where
  steps : ℕ
  pts : Fin (steps + 1) → NNReal
  mono : Monotone pts
  start_eq : pts 0 = 0
  end_eq : pts (Fin.last steps) = t

/-- Mesh `max_i (pts (i + 1) - pts i)` of a partition of `[0, t]`. -/
def TimePartition.mesh {t : NNReal} (π : TimePartition t) : NNReal :=
  Finset.univ.sup fun i : Fin π.steps => π.pts i.succ - π.pts i.castSucc

/-- Left-endpoint Riemann-Itô sum of `H` against `W` along a partition `π` of `[0, t]`. -/
def riemannItoSum {Ω : Type u} {t : NNReal} (π : TimePartition t)
    (W H : NNReal → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin π.steps,
    H (π.pts i.castSucc) ω * (W (π.pts i.succ) ω - W (π.pts i.castSucc) ω)

/-- `I` is a continuous `F`-adapted Itô stochastic integral of `H` with respect to `W` under `P`:
it is `F`-adapted with `P`-almost surely continuous sample paths, and for every `t ≥ 0` the
left-endpoint Riemann-Itô sums on `[0, t]` converge in `P`-probability to `I t` as the partition
mesh tends to `0`. -/
def IsItoIntegral {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (F : Filtration NNReal mΩ) (P : Measure Ω) (W H I : NNReal → Ω → ℝ) : Prop :=
  Adapted F I ∧
    (∀ᵐ ω ∂P, Continuous fun t => I t ω) ∧
    ∀ (t : NNReal) (ε : ℝ), 0 < ε → ∀ (η : ENNReal), 0 < η →
      ∃ δ : NNReal, 0 < δ ∧ ∀ π : TimePartition t, π.mesh < δ →
        P {ω | ε < |riemannItoSum π W H ω - I t ω|} < η

/-- `X` is a strong solution on `[0, ∞)` to the scalar Itô stochastic differential equation
`dX_t = b(t, X_t) dt + a(t, X_t) dW_t`, with no prescribed initial condition. -/
def IsSDESolution {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (F : Filtration NNReal mΩ) (P : Measure Ω) (W : NNReal → Ω → ℝ)
    (b a : NNReal × ℝ → ℝ) (X : NNReal → Ω → ℝ) : Prop :=
  Adapted F X ∧
    (∀ᵐ ω ∂P, Continuous fun t => X t ω) ∧
    ∃ I : NNReal → Ω → ℝ,
      IsItoIntegral F P W (fun t ω => a (t, X t ω)) I ∧
      ∀ t : NNReal, ∀ᵐ ω ∂P,
        X t ω = X 0 ω +
          (∫ s in (0 : ℝ)..(t : ℝ), b (Real.toNNReal s, X (Real.toNNReal s) ω)) + I t ω

/-- For any two strong solutions `X` and `Y` of `dX_t = b^-(t, X_t) dt + a(t, X_t) dW_t` and
`dY_t = b^+(t, Y_t) dt + a(t, Y_t) dW_t` with Lipschitz coefficients `b^-`, `b^+`, `a` satisfying
`b^- < b^+` pointwise, the inverse comparison principle
`P[X_s ≥ Y_s, ∀ 0 ≤ s ≤ t | X_t = z = Y_t] = 1` holds for every `t ≥ 0` and almost every common
value `z` on `{X_t = Y_t}`. -/
theorem main :
    ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration NNReal mΩ) (W : NNReal → Ω → ℝ),
      IsFiltrationBrownian F P W →
      ∀ (bMinus bPlus a : NNReal × ℝ → ℝ) (KMinus KPlus Ka : NNReal),
        LipschitzWith KMinus bMinus →
        LipschitzWith KPlus bPlus →
        LipschitzWith Ka a →
        (∀ (t : NNReal) (x : ℝ), bMinus (t, x) < bPlus (t, x)) →
        ∀ (X Y : NNReal → Ω → ℝ),
          IsSDESolution F P W bMinus a X →
          IsSDESolution F P W bPlus a Y →
          ∀ t : NNReal,
            ∀ᵐ z ∂Measure.map (X t) (P.restrict {ω | X t ω = Y t ω}),
              condDistrib id (fun ω => (X t ω, Y t ω)) P (z, z)
                {ω | ∀ s : NNReal, s ≤ t → Y s ω ≤ X s ω} = 1 := by
  sorry

end OMA.S_mo_450502
