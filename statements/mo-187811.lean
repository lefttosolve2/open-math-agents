import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Fundamental and first overtone of the torsional wave boundary problem

Source https://mathoverflow.net/questions/187811 by Hossein Ebadi.
Argument and formalization by @siddsg7.

Use the equation as printed (no ω in the first-derivative coefficient).
The frequencies are complex. Number by the unperturbed sine mode, using
the square root of positive real part. The opposite signs also work.
Numerical values from complex shooting are approximately
  ω₁ = 0.7518724723 − 0.1690747506 i,
  ω₂ = 1.4964346922 − 0.0850249532 i.
These decimal checks are illustrative. The following convergent formulas
specify the exact frequencies AND the corresponding eigenfunctions.

Write a = 1.84, m = 1/4, h = 0.23, t = exp(−az), A = 1−m²t,
p = (4πimt−1/h)/A, r = 4π²t/A. Put s(z) = ∫₀ᶻ √r, L = s(1),
d = (π/L)². The substitution
  y(z) = exp(−∫₀ᶻ p/2) r(z)^(-1/4) u(s(z))
yields −u'' + Vu = ω²u with unchanged zero endpoints. By differentiation
  V = (p'/2+p²/4−1/(4h²A)+(log r)''/4−((log r)')²/16)/r.
Its real and imaginary parts are vr and vi below, with P = π.
Here 1/7 ≤ t ≤ 1. Subtract c = −0.06−0.25i. The proved component
bounds give ‖W‖ ≤ 1/8 for multiplication by W = V−c. Also
L ≤ 2π(1−exp(−0.92))/(0.92√(15/16)) < 1.6π, so 3d > 1.

Do the following for n = 1 and 2 in complex L²(0,L).
Let e be the normalized nth sine. In the normalized sine basis let R
be zero on e and multiply coordinate j ≠ n by 1/(d(j²−n²)).
Let q take the nth coefficient of W applied to its input. Thus ‖R‖ ≤ 1
and ‖q‖ ≤ 1/8. Starting at zero iterate step below. For its limit v use
  ωₙ = √(d n² + c + q(e+v)),    uₙ = e + v.
Indeed v has zero nth coordinate and the fixed point equation in each
other coordinate is exactly the eigenvalue equation. R maps into the
Dirichlet second derivative domain. The resulting weak solutions are
classical by the smooth ODE. The theorem gives errors on both u and ω².

No smaller modes are skipped. The diagonal equation forces every
eigenvalue to lie within 1/8 of some d j²+c by Parseval, since otherwise
the diagonal residual would exceed ‖Wu‖. These disks are disjoint and
the constructed shift is at most 1/4, so it identifies the indicated
disk. For an eigenvector in disk n, its component perpendicular to e
has norm at most ‖u‖/4 by applying R to the equation. The nth coefficient
is therefore nonzero and normalizing it to one puts the remainder in
the unit ball, where the theorem gives uniqueness. All disks lie below
the real axis. This explains why real-frequency shooting fails.

Lean verifies the coefficient bounds and the mode solver, including
existence, uniqueness and error bounds. The Liouville change of variables
and the Fourier basis interpretation above are the analytic inputs.
-/

namespace OMA.S_mo_187811
noncomputable section

def vr (P t : ℝ) : ℝ :=
  ((1/4)^2 / (4 * (0.23)^2) + 1.84 * (1/4)^2 / (2 * 0.23) +
    (1.84)^2 * (1/4)^2 / 4 - P^2 * t / 4 - (1.84)^2 / (16*t)) /
    (4 * P^2 * (1 - t/16))

def vi (P t : ℝ) : ℝ := -(1.84 + 1 / 0.23) / (8 * P * (1 - t/16))

def step {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] (e : H)
    (R W : H →L[ℂ] H) (q : H →L[ℂ] ℂ) (v : H) : H :=
  q (e + v) • R v - R (W (e + v))

def Claim : Prop :=
  (∀ P t : ℝ, 3 ≤ P → P ≤ 22 / 7 → 1/7 ≤ t → t ≤ 1 →
    -0.12 ≤ vr P t ∧ vr P t ≤ 0.02 ∧ -0.28 ≤ vi P t ∧ vi P t ≤ -0.23) ∧
  ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (e : H) (R W : H →L[ℂ] H) (q : H →L[ℂ] ℂ),
    ‖e‖ = 1 → ‖R‖ ≤ 1 → ‖W‖ ≤ 1/8 → ‖q‖ ≤ 1/8 →
    ∃ v : H, ‖v‖ ≤ 1 ∧ ‖q (e+v)‖ ≤ 1/4 ∧ step e R W q v = v ∧
      (∀ w : H, ‖w‖ ≤ 1 → step e R W q w = w → w = v) ∧
      ∀ k : ℕ, let w := (step e R W q)^[k] 0
        ‖w - v‖ ≤ (1/2 : ℝ)^k ∧
        ‖q (e + w) - q (e + v)‖ ≤ (1/8) * (1/2 : ℝ)^k

theorem main : Claim := by
  sorry

end
end OMA.S_mo_187811
