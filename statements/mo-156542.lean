import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Almost a Green formula

Source: https://mathoverflow.net/questions/156542

Let `Omega = R^{n-1} x {x_n > 0}` be the open upper half-space in `R^n` (`n >= 1`), let
`v in L^2(Omega)`, and let `phi in C^infty(closure Omega)` have compact support in
`closure Omega`. The question asks whether the half-space integration-by-parts identity

  (1 / 2) * integral_Omega |v(x', x_n)|^2 * d_{x_n} phi(x', x_n) dx
    = - integral_Omega (d_{x_n} v, v) * phi dx
      - (1 / 2) * integral_{R^{n-1}} |v(x', 0)|^2 * phi(x', 0) dx'

holds whenever `v in H^{1/2}((0, +infty), L^2(R^{n-1}))`.

We formalize the concrete yes/no question for real-valued functions using the intrinsic
Gagliardo-Slobodeckij Bochner norm on `H^{1/2}((0, +infty), L^2(R^{n-1}))`: because general
elements of fractional Sobolev spaces `H^s((0, +infty), L^2(R^{n-1}))` are neither
classically differentiable in `x_n` nor defined pointwise on the null boundary `{x_n = 0}`,
the equality is stated in the standard Sobolev extension sense (valid for all `s > 1/2`),
requiring the boundary trace `v |-> v(., 0)` in `L^2(R^{n-1})` and, for each test function
`phi in C_c^infty(closure Omega)`, the normal-derivative pairing
`v |-> integral_Omega (d_{x_n} v, v) * phi` to extend continuously in the
`H^{1/2}((0, +infty), L^2(R^{n-1}))` topology from `C_c^infty(closure Omega)` so that the
Green identity holds for all `v in H^{1/2}((0, +infty), L^2(R^{n-1}))` and all
`phi in C_c^infty(closure Omega)`.
-/

namespace OMA.S_mo_156542

open MeasureTheory
open scoped ContDiff ENNReal Topology

/-- The boundary hyperplane `R^{n-1}` of the upper half-space in `R^n`. -/
abbrev Bdry (n : ℕ) : Type := Fin (n - 1) → ℝ

/-- The open upper half-space `Omega = R^{n-1} x (0, +infty)`. -/
def HalfSpace (n : ℕ) : Set (Bdry n × ℝ) := {x | 0 < x.2}

/-- The closed upper half-space `closure Omega = R^{n-1} x [0, +infty)`. -/
def ClosedHalfSpace (n : ℕ) : Set (Bdry n × ℝ) := {x | 0 ≤ x.2}

/-- Smooth functions on `closure Omega` with compact support in `closure Omega`,
defined as restrictions of `C^infty` functions on `R^{n-1} x R` whose support in
`closure Omega` has compact closure. -/
def IsSmoothCompactClosedHalfSpace (n : ℕ) (φ : Bdry n × ℝ → ℝ) : Prop :=
  (∃ Φ : Bdry n × ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ x ∈ ClosedHalfSpace n, Φ x = φ x) ∧
  IsCompact (closure {x ∈ ClosedHalfSpace n | φ x ≠ 0})

/-- Partial derivative `d_{x_n} f(x', x_n)` in the normal coordinate `x_n`. -/
noncomputable def normalDeriv (n : ℕ) (f : Bdry n × ℝ → ℝ) (x : Bdry n × ℝ) : ℝ :=
  deriv (fun t : ℝ => f (x.1, t)) x.2

/-- Squared Gagliardo-Slobodeckij seminorm of `v` in `H^{1/2}((0, +infty), L^2(R^{n-1}))`. -/
noncomputable def h12SeminormSq (n : ℕ) (v : Bdry n × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
    (∫⁻ x' : Bdry n, ENNReal.ofReal ((v (x', t) - v (x', s)) ^ 2)) /
      ENNReal.ofReal ((t - s) ^ 2)

/-- Squared norm of `v` in `H^{1/2}((0, +infty), L^2(R^{n-1}))`. -/
noncomputable def h12NormSq (n : ℕ) (v : Bdry n × ℝ → ℝ) : ℝ≥0∞ :=
  (∫⁻ x in HalfSpace n, ENNReal.ofReal ((v x) ^ 2)) + h12SeminormSq n v

/-- Membership in `H^{1/2}((0, +infty), L^2(R^{n-1}))` (with `v in L^2(Omega)`). -/
def MemH12HalfLineL2 (n : ℕ) (v : Bdry n × ℝ → ℝ) : Prop :=
  MemLp v 2 (volume.restrict (HalfSpace n)) ∧ h12SeminormSq n v < ⊤

/-- Convergence `u_k -> v` in the `H^{1/2}((0, +infty), L^2(R^{n-1}))` seminorm. -/
def H12Tendsto (n : ℕ) (u : ℕ → Bdry n × ℝ → ℝ) (v : Bdry n × ℝ → ℝ) : Prop :=
  Filter.Tendsto (fun k => h12NormSq n (u k - v)) Filter.atTop (𝓝 0)

/-- Sequential continuity on `H^{1/2}((0, +infty), L^2(R^{n-1}))` with respect to the
`H^{1/2}` norm topology. -/
def H12SeqContinuous (n : ℕ) {α : Type*} [TopologicalSpace α]
    (F : (Bdry n × ℝ → ℝ) → α) : Prop :=
  ∀ (u : ℕ → Bdry n × ℝ → ℝ) (v : Bdry n × ℝ → ℝ),
    (∀ k, MemH12HalfLineL2 n (u k)) → MemH12HalfLineL2 n v →
    H12Tendsto n u v → Filter.Tendsto (fun k => F (u k)) Filter.atTop (𝓝 (F v))

/-- The half-space Green identity extends to all `v in H^{1/2}((0, +infty), L^2(R^{n-1}))`
and all `phi in C_c^infty(closure Omega)` via continuous extensions of the boundary trace
`v |-> v(., 0)` in `L^2(R^{n-1})` and the normal-derivative pairing
`v |-> integral_Omega (d_{x_n} v, v) * phi` from `C_c^infty(closure Omega)`. -/
def GreenFormulaOnH12 (n : ℕ) : Prop :=
  ∃ (trace0 : (Bdry n × ℝ → ℝ) → Lp ℝ 2 (volume : Measure (Bdry n)))
    (derivPair : (Bdry n × ℝ → ℝ) → (Bdry n × ℝ → ℝ) → ℝ),
    H12SeqContinuous n trace0 ∧
    (∀ v, IsSmoothCompactClosedHalfSpace n v →
      (trace0 v : Bdry n → ℝ) =ᵐ[volume] fun x' => v (x', 0)) ∧
    (∀ φ, IsSmoothCompactClosedHalfSpace n φ →
      H12SeqContinuous n (derivPair φ) ∧
      ∀ v, IsSmoothCompactClosedHalfSpace n v →
        derivPair φ v = ∫ x in HalfSpace n, normalDeriv n v x * v x * φ x) ∧
    ∀ v φ, MemH12HalfLineL2 n v → IsSmoothCompactClosedHalfSpace n φ →
      (1 / 2 : ℝ) * ∫ x in HalfSpace n, (v x) ^ 2 * normalDeriv n φ x =
        -derivPair φ v -
          (1 / 2 : ℝ) * ∫ x' : Bdry n, ((trace0 v : Bdry n → ℝ) x') ^ 2 * φ (x', 0)

theorem main : ∀ n : ℕ, 1 ≤ n → GreenFormulaOnH12 n := by
  sorry

end OMA.S_mo_156542
