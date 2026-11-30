import Mathlib

/-!
# Geodesics for a Cone Metric

Source: https://mathoverflow.net/questions/90847
Credit: @pankajarm

What is stated:
Refutes the claim that on every surface S with a conformally Euclidean metric
|f(z)||dz| (f meromorphic), punctured at the zeroes and poles of f to form S*,
every homotopy class of curves in S* contains a (unique) geodesic. Specifically,
for S = C with the holomorphic differential f(z) dz = z dz (so S* = C \ {0}),
consider curves from 1 to i in S*:
(1) Every C^1 curve in C \ {0} from 1 to i has |z||dz|-length strictly greater
    than 1;
(2) There is a homotopy class of curves in C \ {0} from 1 to i containing smooth
    curves of |z||dz|-length arbitrarily close to 1 (so no length-minimizing
    geodesic exists in that homotopy class);
(3) No C^2 curve in C \ {0} from 1 to i satisfies the local constant-speed
    geodesic equation d^2/dt^2 (gamma(t)^2) = 0 on [0, 1] (since z -> z^2/2 is
    a local isometry from (C \ {0}, |z||dz|) to Euclidean C \ {0}).

Reading choices:
- We state the concrete counterexample from the accepted answer: S = C,
  f(z) = z, S* = C \ {0}, endpoints 1 and i.
- Because the word geodesic can mean either a length-minimizer in its homotopy
  class or a solution to the constant-speed geodesic ODE, both are ruled out
  explicitly in the conclusion.
- Curves are parametrized on [0, 1] via functions R -> C; C^1 regularity on
  [0, 1] is formalized as differentiability at every t in [0, 1] with continuous
  derivative on [0, 1], and homotopy rel {0, 1} in C \ {0} is formalized by a
  continuous map H : R x R -> C on [0, 1] x [0, 1] avoiding 0.

Asks left out:
None; the single yes/no question is settled negatively by this counterexample.

How it is settled:
Refuted via the local isometry w(t) = gamma(t)^2 / 2 mapping (C \ {0}, |z||dz|)
to Euclidean C \ {0}: any curve from 1 to i maps to a curve from 1/2 to -1/2
avoiding 0, which cannot be the straight line segment and must have Euclidean
length strictly > 1, whereas smooth curves r(t) * exp(i * pi * t / 2) in the
same homotopy class approach length 1.
-/

namespace OMA.S_mo_90847

/-- Length of a curve gamma : R -> C on [0, 1] in the cone metric |z||dz|. -/
noncomputable def coneLength (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖γ t‖ * ‖deriv γ t‖

/-- Homotopy rel endpoints {0, 1} between two curves from 1 to i in C \ {0}. -/
def HomotopicInPuncturedPlane (γ₁ γ₂ : ℝ → ℂ) : Prop :=
  ∃ H : ℝ × ℝ → ℂ,
    ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) = γ₁ t ∧ H (1, t) = γ₂ t) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = 1 ∧ H (s, 1) = Complex.I) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ≠ 0)

theorem main :
    (∀ γ : ℝ → ℂ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t) →
      ContinuousOn (deriv γ) (Set.Icc (0 : ℝ) 1) →
      γ 0 = 1 → γ 1 = Complex.I →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0) →
      1 < coneLength γ) ∧
    (∃ γ₀ : ℝ → ℂ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ₀ t ≠ 0) ∧ γ₀ 0 = 1 ∧ γ₀ 1 = Complex.I ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ γ : ℝ → ℂ,
          ContDiff ℝ 1 γ ∧ γ 0 = 1 ∧ γ 1 = Complex.I ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0) ∧
          HomotopicInPuncturedPlane γ₀ γ ∧
          coneLength γ < 1 + ε) ∧
    (¬ ∃ γ : ℝ → ℂ,
      ContDiff ℝ 2 γ ∧ γ 0 = 1 ∧ γ 1 = Complex.I ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (deriv (fun s => (γ s) ^ 2)) t = 0) := by
  sorry

end OMA.S_mo_90847
