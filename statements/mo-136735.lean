import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith

/-!
# Simultaneous test data for the Stokes semigroup norms
Source: https://mathoverflow.net/questions/136735

Fix any one of the Stokes realizations on X=L^q_σ for which the bounded
analytic semigroup theory used in the question applies. Write S(t) for
exp(-tA) and B(t) for A S(t). The standard bounds are uniform for t>0
on S(t) and t B(t). We use only their action on v and Av and the
commutation B(t)v=S(t)Av on D(A). On this domain the trajectory is
continuous for t>0, with its measurable extension at zero.

For every compactly supported smooth solenoidal v, both traces required
for the usual Dirichlet Stokes domain and the local W²,q condition are
automatic, -Δv itself is a solenoidal test field and P_q fixes it. Thus
Av=-Δv simultaneously for every admissible q. The theorem below gives
membership for every such pair (v,Av), even for 0<s<1. In particular
one can vary q and take s=p, α=1-1/p for all 1<p<∞. No assertion about
unbounded semigroups or endpoint exponents is needed.
-/

open MeasureTheory Set
namespace OMA.S_mo_136735

theorem main : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S B : ℝ → X →L[ℝ] X) (M : ℝ), 0 ≤ M →
    (∀ t : ℝ, 0 < t → ‖S t‖ ≤ M ∧ t * ‖B t‖ ≤ M) →
    ∀ v w : X, (∀ t : ℝ, 0 < t → B t v = S t w) →
    Measurable (fun t => ‖B t v‖) →
    ∀ α s : ℝ, 0 < α → α < 1 → 0 < s →
    IntegrableOn (fun t : ℝ => (t^(1-α)*‖B t v‖)^s/t) (Ioi 0) := by
  sorry

end OMA.S_mo_136735
