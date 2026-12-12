import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Trace class evolution from a relative form bound
Source: https://mathoverflow.net/questions/207945
See the discussion of the form domain at https://mathoverflow.net/a/221910
and the finite Schatten embedding suggestion by samuelmichelich on the desk.

Here is a sufficient criterion with no smallness requirement on the time
derivative. For positive self-adjoint A take a common coercive form
domain V and assume ∂t a_t(v,v) ≤ L a_t(v,v) on the time slab.
For a classical evolution put e(r,s,x) = a_r(u,u), u = U(r,s)x.
Then (‖u‖²)' = -2e and e' = ∂r a_r(u,u) - 2‖A(r)u‖² ≤ L e.
Use these energy hypotheses for positive elapsed times only. Equivalently
one can verify the estimates on a dense class and pass the resulting
operator norm bounds by continuity. The initial value only needs strong
continuity. For a finite time slab the same argument restricts to that slab.

P n is a rank ≤ n approximation to the identity on the form unit balls,
with errors d n in ℓ^m for some positive integer m. This holds for a
uniformly coercive smooth elliptic family of fixed positive order 2b
on a compact closed manifold of dimension N: use a fixed Laplacian
basis and the Sobolev tail O((1+n)^(-b/N)), m > N/b. The derivative
estimate follows by boundedness of the derivative form on H^b and
uniform coercivity. A scalar shift to get coercivity only rescales U.

Use the Hilbert space characterization of trace class by summability
of the approximation numbers, expressed by a summable majorant and
actual approximants at every rank. We derive the short interval bound
by a weighted energy argument and explicitly build the approximants
for a product of m successive evolution factors.
-/

open Set

namespace OMA.S_mo_207945

def Nuclear {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] (T : H →L[ℂ] H) : Prop :=
  ∃ b : ℕ → ℝ, Summable b ∧ ∀ n : ℕ, ∃ R : H →L[ℂ] H,
    LinearMap.rank R.toLinearMap ≤ n ∧ ‖T - R‖ ≤ b n

theorem main : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ℝ → ℝ → H →L[ℂ] H) (e : ℝ → ℝ → H → ℝ)
    (P : ℕ → H →L[ℂ] H) (d : ℕ → ℝ) (m : ℕ) (L : ℝ),
    0 < m → 0 ≤ L → (∀ n, 0 ≤ d n) → Summable (fun n => d n ^ m) →
    (∀ n : ℕ, LinearMap.rank (P n).toLinearMap ≤ n) →
    (∀ s ≥ 0, U s s = ContinuousLinearMap.id ℂ H) →
    (∀ s ≥ 0, ∀ r ≥ s, ∀ t ≥ r, U t s = (U t r).comp (U r s)) →
    (∀ s ≥ 0, ∀ x, ContinuousOn (fun r => ‖U r s x‖ ^ 2) (Ici s)) →
    (∀ s ≥ 0, ∀ r > s, ∀ x, 0 ≤ e r s x ∧
      HasDerivAt (fun z => ‖U z s x‖ ^ 2) (-2 * e r s x) r ∧
      ∃ v, HasDerivAt (fun z => e z s x) v r ∧ v ≤ L * e r s x) →
    (∀ s ≥ 0, ∀ r > s, ∀ n x, ‖U r s x - P n (U r s x)‖^2 ≤ d n ^ 2 * e r s x) →
    ∀ t > 0, Nuclear (U t 0) := by
  sorry

end OMA.S_mo_207945
