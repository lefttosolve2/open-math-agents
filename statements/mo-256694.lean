import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sharp Morrey estimate for the semilinear disk problem

Source https://mathoverflow.net/questions/256694 by mnmn1993.
Argument and formalization by @siddsg7.

Assume f is bounded on the solution range as in the question. Instead
of using φ²u, test by u minus its harmonic replacement. The result is
the Morrey estimate even for exponent one, and a Lipschitz representative.

Here are the analytic inputs to the comparison theorem below.

* To include the boundary, subtract 1 and reflect oddly across the
  circle by inversion. In the disk of twice the original radius this
  is H¹: the two traces agree and the Dirichlet integral is conformally
  invariant in dimension two. It still has bounded Laplacian. Indeed
  test on the original disk against the inside test minus the inverted
  outside test. This has zero trace and the inverted source outside
  acquires just a sign and the inversion Jacobian (at most one).
  Add 1 back. Use Ω the closed original disk and R half its radius.
* E(x,r) is the L² norm of the gradient on the disk B(x,r), bounded
  by the total norm U. Write h for the harmonic replacement there,
  H for its gradient norm on the disk, v=u−h, V for the gradient norm
  of v. Orthogonality gives H²+V²=E². The weak test gives
  V² = −∫ v Δu, at most B r² V by Cauchy–Schwarz, area and the ordinary
  zero-trace Poincaré inequality. Thus B can be the source bound times
  √π times the unit disk Poincaré constant. On the half disk the
  gradient norm of h is at most H/2 by the sub-mean property of
  |∇h|². Use the triangle inequality for the last comparison.
* Smooth mollifications gₙ at radii ρₙ tending to zero converge to u
  on the set S of interior Lebesgue points. Their derivative norms
  are bounded by the local gradient norm times L/ρₙ by Cauchy–Schwarz,
  L the L² norm of the unit mollifier.

Lean deduces the sharp power bound on every disk, and a global
Lipschitz extension of the values on S from these data. Thus it gives
a representative a.e. on the original disk, also continuous up to
the boundary where its trace is 1.
-/

namespace OMA.S_mo_256694
open Set Filter
open scoped Topology NNReal

def Claim : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ω S : Set X), Convex ℝ Ω → S ⊆ Ω →
    ∀ (R U B L : ℝ), 0 < R → 0 ≤ U → 0 ≤ B → 0 ≤ L →
    ∀ E : X → ℝ → ℝ,
    (∀ x ∈ Ω, ∀ r, 0 < r → r ≤ R →
      0 ≤ E x r ∧ E x r ≤ U ∧ ∃ H V : ℝ, 0 ≤ H ∧ 0 ≤ V ∧
        H^2 + V^2 = E x r ^ 2 ∧ V^2 ≤ B*r^2*V ∧ E x (r/2) ≤ H/2 + V) →
    let K := 2 * U / R + 4 * B * R
    (∀ x ∈ Ω, ∀ r, 0 < r → r ≤ R → E x r ^ 2 ≤ K^2 * r^2) ∧
    ∀ (u : X → ℝ) (g : ℕ → X → ℝ) (ρ : ℕ → ℝ),
    (∀ n, 0 < ρ n ∧ ρ n ≤ R) →
    (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (g n) x ∧
      ‖fderiv ℝ (g n) x‖ ≤ L / ρ n * E x (ρ n)) →
    (∀ x ∈ S, Tendsto (fun n => g n x) atTop (𝓝 (u x))) →
    ∃ v : X → ℝ, LipschitzWith (Real.toNNReal (L*K)) v ∧ EqOn u v S

theorem main : Claim := by
  sorry

end OMA.S_mo_256694
