import Mathlib

/-!
# Differentiability of integral w.r.t. hitting time of Brownian Motion

Source: https://mathoverflow.net/questions/111088
Credit: @SirMacke

Let `x̄ ∈ ℝⁿ`, `t̄ ∈ ℝ`, `η > 0`, and let `U` be the open `η`-ball in `ℝⁿ × ℝ` centred at
`(x̄, t̄)`. For `(x₀, t₀)` an `n`-dimensional Brownian motion `B` starts at time `t₀` at `x₀`, and
`τ(x₀, t₀) = inf {t : √(|B_t - x̄|² + |t - t̄|²) ≥ η}` is the first time the space-time path
`(B_t, t)` leaves `U`. For `f` continuous on the boundary sphere `∂U`,
`F(x₀, t₀) = E[f(B_τ, τ)]`. The conjecture: `F` is differentiable at `(x̄, t̄)`.

Formalization choices:
* `f` lives on the boundary of a ball in `ℝⁿ × ℝ`, so `f(B_τ)` in the source is read as
  `f(B_τ, τ)`, the exit point of the space-time path `(B_t, t)`.
* The Brownian motion started at `x₀` at time `t₀` is `B_{t₀ + s} = x₀ + W_s` (`s ≥ 0`), where
  `W` is a standard `n`-dimensional Brownian motion on a probability space `(Ω, P)`: its
  coordinates are independent real Brownian motions (Mathlib's `IsBrownianReal`, started at
  `0` with almost surely continuous paths). The law of `F` does not depend on the choice of
  `(Ω, P, W)`, and the statement is made for every such choice.
* The infimum runs over times `t ≥ t₀` (the motion starts at `t₀`); it is written as
  `t₀ + σ`, with `σ` the elapsed time. The set is nonempty because the time coordinate alone
  leaves the ball.
* `F` is defined by the same formula on all of `ℝⁿ × ℝ`; only its values on the open set `U`
  matter for differentiability at the centre `(x̄, t̄)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_111088

/-- `W` is a standard `n`-dimensional Brownian motion under `P`: its coordinate processes
are real Brownian motions and are mutually independent. -/
def IsStdBrownian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (P : Measure Ω) : Prop :=
  (∀ i : Fin n, IsBrownianReal (fun t ω => W t ω i) P) ∧
    iIndepFun (fun (i : Fin n) (ω : Ω) (t : ℝ≥0) => W t ω i) P

/-- The elapsed time `τ(x₀, t₀) - t₀` until the space-time path `(x₀ + W_s, t₀ + s)` satisfies
`√(|x₀ + W_s - x̄|² + |t₀ + s - t̄|²) ≥ η`. -/
noncomputable def exitDelay {n : ℕ} {Ω : Type*}
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (xbar : EuclideanSpace ℝ (Fin n))
    (tbar η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (ω : Ω) : ℝ≥0 :=
  sInf {s : ℝ≥0 | η ≤ Real.sqrt (‖x₀ + W s ω - xbar‖ ^ 2 + (t₀ + (s : ℝ) - tbar) ^ 2)}

/-- `F(x₀, t₀) = ∫ f(B_τ, τ) dP`, with `B_τ = x₀ + W_{τ - t₀}`. -/
noncomputable def F {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (xbar : EuclideanSpace ℝ (Fin n))
    (tbar η : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  ∫ ω, f (p.1 + W (exitDelay W xbar tbar η p.1 p.2 ω) ω,
          p.2 + (exitDelay W xbar tbar η p.1 p.2 ω : ℝ)) ∂P

theorem main :
    ∀ (n : ℕ) (xbar : EuclideanSpace ℝ (Fin n)) (tbar η : ℝ), 0 < η →
    ∀ (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
    ContinuousOn f
      {p : EuclideanSpace ℝ (Fin n) × ℝ |
        Real.sqrt (‖p.1 - xbar‖ ^ 2 + (p.2 - tbar) ^ 2) = η} →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)), IsStdBrownian W P →
    DifferentiableAt ℝ (F P W xbar tbar η f) (xbar, tbar) := by
  sorry

end OMA.S_mo_111088
