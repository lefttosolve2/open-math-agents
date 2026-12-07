import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OMA.S_mo_376264

/-- The open upper half-ball `B_R^+ = {x ∈ ℝ^{n+1} : ‖x‖ < R ∧ x_{n+1} > 0}`. -/
def openHalfBall (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | ‖x‖ < R ∧ 0 < x (Fin.last n)}

/-- The directional partial derivative `∂_{x_i} u(x)` along the `i`-th standard basis vector
of `ℝ^{n+1}`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin (n + 1))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  deriv (fun t : ℝ => u (x + t • EuclideanSpace.single i 1)) 0

/-- The classical Euclidean Laplacian `Δu(x) = ∑_{i=1}^{n+1} ∂_{x_i}^2 u(x)` on `ℝ^{n+1}`. -/
noncomputable def laplacian {n : ℕ}
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ i : Fin (n + 1),
    deriv (fun s : ℝ => deriv (fun t : ℝ => u (x + t • EuclideanSpace.single i 1)) s) 0

/-- A function `u : ℝ^{n+1} → ℝ` is a classical Dirichlet solution of
`-Δu(x) - α u_{x_{n+1}}(x) / (x_{n+1} + ε) = f(x)` in `B_2^+` with `u = 0` on `∂B_2^+`. -/
def IsHalfBallDirichletSolution {n : ℕ} (α ε : ℝ)
    (u f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  ContinuousOn u (closure (openHalfBall n 2)) ∧
    ContDiffOn ℝ 2 u (openHalfBall n 2) ∧
    (∀ x ∈ openHalfBall n 2,
      -laplacian u x - α * partialDeriv (Fin.last n) u x / (x (Fin.last n) + ε) = f x) ∧
    (∀ x ∈ frontier (openHalfBall n 2), u x = 0)

/-- Uniform `C^{1, δ}` bound `‖u‖_{C^{1, δ}(Ω)} ≤ C₁` controlling `u`, `∇u`, and the `δ`-Hölder
seminorm of `∇u` on `Ω`. -/
def IsC1HolderBounded {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (δ C₁ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  (∀ x ∈ Ω, |u x| ≤ C₁) ∧
    (∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ C₁) ∧
    (∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ C₁ * ‖x - y‖ ^ δ)

/-- For `N = n + 1 ≥ 3`, `α > 0`, `C > 0`, and a sequence of classical solutions `u^m` of
`-Δu^m(x) - α u^m_{x_N}(x) / (x_N + ε_m) = f^m(x)` in `B_2^+` with `u^m = 0` on `∂B_2^+`,
`‖∇u^m(x)‖ ≤ 1`, `|f^m(x)| ≤ C`, and `0 < ε_m → 0`, do there exist `C₁ > 0` and `δ > 0`
independent of `m` such that `‖u^m‖_{C^{1, δ}(B_1^+)} ≤ C₁` for every `m`? -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∀ α : ℝ, 0 < α →
        ∀ C : ℝ, 0 < C →
          ∀ (ε : ℕ → ℝ) (u f : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
            (∀ m : ℕ, 0 < ε m) →
            Filter.Tendsto ε Filter.atTop (nhds 0) →
            (∀ m : ℕ, IsHalfBallDirichletSolution α (ε m) (u m) (f m)) →
            (∀ m : ℕ, ∀ x ∈ openHalfBall n 2, ‖fderiv ℝ (u m) x‖ ≤ 1) →
            (∀ m : ℕ, ∀ x ∈ openHalfBall n 2, |f m x| ≤ C) →
            ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ δ : ℝ, 0 < δ ∧
              ∀ m : ℕ, IsC1HolderBounded (openHalfBall n 1) δ C₁ (u m) := by
  sorry

end OMA.S_mo_376264
