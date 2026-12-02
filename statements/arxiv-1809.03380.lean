import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance

/-!
# Can feedback make stochastic vehicle path planning less conservative?

Source: Kazuhide Okamoto and Panagiotis Tsiotras,
*Optimal Stochastic Vehicle Path Planning Using Covariance Steering*,
https://arxiv.org/abs/1809.03380, abstract and Sections II and III-A.

The abstract does not define a measure of conservatism. We interpret its
claim as strict enlargement of the feasible mean-trajectory set in some
instance. The two planners use the same dynamics, terminal distribution and
chance constraints. Open-loop controls have zero gain, as in Section IV-A.
Feasibility uses the original per-step chance constraint (5) and the terminal
distribution (3), before the reformulations used by the numerical solver.
-/

namespace OMA.S_arxiv_1809_03380

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

abbrev Vector (n : ℕ) := Fin n → ℝ
abbrev MeanPath (N n : ℕ) := Fin (N + 1) → Vector n
abbrev RandomPath (Ω : Type) (N n : ℕ) := Fin (N + 1) → Ω → Vector n
abbrev Gains (N n m : ℕ) := Fin N → Matrix (Fin m) (Fin n) ℝ

noncomputable def mean {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (X : Ω → Vector n) : Vector n :=
  ∫ ω, X ω ∂μ

noncomputable def covarianceMatrix {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (X : Ω → Vector n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => covariance (fun ω => X ω i) (fun ω => X ω j) μ

structure PlanningProblem (Ω : Type) [MeasurableSpace Ω] (N n m r : ℕ) where
  horizon_pos : 0 < N
  law : Measure Ω
  probability : IsProbabilityMeasure law
  A : Fin N → Matrix (Fin n) (Fin n) ℝ
  B : Fin N → Matrix (Fin n) (Fin m) ℝ
  D : Fin N → Matrix (Fin n) (Fin r) ℝ
  initial : Ω → Vector n
  noise : Fin N → Ω → Vector r
  initial_measurable : Measurable initial
  noise_measurable : ∀ k, Measurable (noise k)
  initial_gaussian : IsGaussian (law.map initial)
  noise_gaussian : ∀ k, IsGaussian (law.map (noise k))
  noise_mean : ∀ k, mean law (noise k) = 0
  noise_covariance : ∀ k, covarianceMatrix law (noise k) = 1
  noise_independent : iIndepFun noise law
  initial_noise_independent : IndepFun initial (fun ω k => noise k ω) law
  controllable : ∀ a b : Vector n,
    ∃ (x : MeanPath N n) (u : Fin N → Vector m),
      x 0 = a ∧ x (Fin.last N) = b ∧
        ∀ k : Fin N, x k.succ = A k *ᵥ x k.castSucc + B k *ᵥ u k
  terminalMean : Vector n
  terminalCovariance : Matrix (Fin n) (Fin n) ℝ
  terminalCovariance_posDef : terminalCovariance.PosDef
  workspaceVertices : Finset (Vector n)
  obstacleCount : ℕ
  obstacleVertices : Fin obstacleCount → Finset (Vector n)
  riskLimit : ℝ≥0∞
  riskLimit_le_one : riskLimit ≤ 1

variable {Ω : Type} [MeasurableSpace Ω] {N n m r : ℕ}

def PlanningProblem.safeStates (problem : PlanningProblem Ω N n m r) : Set (Vector n) :=
  convexHull ℝ (↑problem.workspaceVertices : Set (Vector n)) \
    ⋃ i, convexHull ℝ (↑(problem.obstacleVertices i) : Set (Vector n))

/-- The mean trajectories realized by a feasible policy with an allowed gain sequence. -/
def feasibleMeanPaths (problem : PlanningProblem Ω N n m r)
    (allowedGains : Set (Gains N n m)) : Set (MeanPath N n) :=
  {nominal | ∃ (v : Fin N → Vector m) (K : Gains N n m)
      (x y : RandomPath Ω N n),
    K ∈ allowedGains ∧
    x 0 = problem.initial ∧
    (∀ ω, y 0 ω = problem.initial ω - mean problem.law problem.initial) ∧
    (∀ (k : Fin N) ω, y k.succ ω =
      problem.A k *ᵥ y k.castSucc ω + problem.D k *ᵥ problem.noise k ω) ∧
    (∀ (k : Fin N) ω, x k.succ ω =
      problem.A k *ᵥ x k.castSucc ω +
        problem.B k *ᵥ (v k + K k *ᵥ y k.castSucc ω) + problem.D k *ᵥ problem.noise k ω) ∧
    (∀ k, Measurable (x k)) ∧
    (∀ k : Fin N, problem.law {ω | x k.castSucc ω ∉ problem.safeStates} ≤ problem.riskLimit) ∧
    IsGaussian (problem.law.map (x (Fin.last N))) ∧
    mean problem.law (x (Fin.last N)) = problem.terminalMean ∧
    covarianceMatrix problem.law (x (Fin.last N)) = problem.terminalCovariance ∧
    (∀ k, nominal k = mean problem.law (x k))}

theorem main :
    ∃ (Ω : Type) (space : MeasurableSpace Ω) (N n m r : ℕ)
      (problem : @PlanningProblem Ω space N n m r),
      @feasibleMeanPaths Ω space N n m r problem {0} ⊂
        @feasibleMeanPaths Ω space N n m r problem Set.univ := by
  sorry

end OMA.S_arxiv_1809_03380
