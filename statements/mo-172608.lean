import Mathlib

/-!
# Holder continuity of Poisson equation with divergence free drift

Source: https://mathoverflow.net/questions/172608
Credit: @SirMacke

> Suppose $u_m$ is a smooth solution of a elliptic equation of the form
> $$ -\Delta u_m(x) + a_m(x) \cdot \nabla u_m(x) = f_m(x) \qquad B_1 $$ with $ u_m=0 $ on
> $\partial B_1$. $B_1 $ is the open unit ball centered at the origin in $ R^N$.
> $a_m(x)$ is a smooth divergence free drift whose suppose is contained in $B_\frac{1}{m}$ and
> whose $L^N $ norm is constant (but maybe not small). Here $f_m$ is bounded in, say $L^\infty$.
> My question is can one obtain uniform Holder bounds on $u_m$?

What is stated (the affirmative answer): for every such sequence, the `u_m` are uniformly Hölder
continuous on `B_1`: there are an exponent `α ∈ (0,1]` and a constant `C`, independent of `m`,
with `|u_m(x) - u_m(y)| ≤ C ‖x - y‖^α` for all `m ≥ 1` and `x, y ∈ B_1`.

Conventions:
* `ℝ^N` is `EuclideanSpace ℝ (Fin N)`, `N ≥ 1`; `B_r` is `Metric.ball 0 r`, `B_1` open,
  `∂B_1 = Metric.sphere 0 1`. The index `m` runs over `m ≥ 1`.
* `C^∞` is `ContDiff ℝ (⊤ : ℕ∞)` (smooth, not analytic).
* "smooth solution with `u_m = 0` on `∂B_1`": `u_m` is `C^∞` on the open ball, continuous on the
  closed ball, vanishes on the sphere and satisfies the equation pointwise in `B_1`.
* `Δ` is Mathlib's Laplacian (sum of pure second derivatives), `a · ∇u` at `x` is
  `fderiv ℝ u x (a x)`.
* "smooth divergence free drift supported in `B_{1/m}`": `a_m : ℝ^N → ℝ^N` is `C^∞` on `ℝ^N`,
  its divergence (the trace of its derivative) vanishes everywhere, and its support lies in
  `B_{1/m}`.
* "`L^N` norm constant": `‖a_m‖_{L^N(ℝ^N)} = L` for one `L ≥ 0` and all `m`
  (the Euclidean norm of the vector field, Lebesgue measure).
* "`f_m` bounded in `L^∞`": `|f_m(x)| ≤ M` on `B_1` for one `M` and all `m`.
-/

open Laplacian MeasureTheory

namespace OMA.S_mo_172608

/-- The divergence of a vector field: the trace of its derivative. -/
noncomputable def divergence {N : ℕ} (a : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
    ((fderiv ℝ a x : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
      EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))

theorem main :
    ∀ (N : ℕ), 1 ≤ N →
    ∀ (a : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (u f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (L M : ℝ),
      0 ≤ L →
      (∀ m, 1 ≤ m →
        ContDiff ℝ (⊤ : ℕ∞) (a m) ∧
        (∀ x, divergence (a m) x = 0) ∧
        Function.support (a m) ⊆ Metric.ball 0 (1 / (m : ℝ)) ∧
        eLpNorm (a m) (N : ENNReal) volume = ENNReal.ofReal L ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (u m) (Metric.ball 0 1) ∧
        ContinuousOn (u m) (Metric.closedBall 0 1) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, u m x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          -(Δ (u m)) x + fderiv ℝ (u m) x (a m x) = f m x) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, |f m x| ≤ M)) →
      ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ C : ℝ, ∀ m, 1 ≤ m →
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          |u m x - u m y| ≤ C * ‖x - y‖ ^ α := by
  sorry

end OMA.S_mo_172608
