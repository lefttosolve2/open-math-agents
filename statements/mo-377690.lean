import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sharp Poincaré inequality and its equality cases
Source: https://mathoverflow.net/questions/377690
Use the orthonormal spectral resolution in the displayed mini-max
principle in the question. On the form domain the squared L² norm
N and energy E are the two sums below. I indexes the allowed modes.

On a compact connected closed manifold or with Neumann boundary
conditions take the mean-zero space for a positive constant. Without
removing constants the bottom is zero. With several components remove
all zero modes. With Dirichlet data use the full zero-trace space.
The argument also covers higher mini-max spaces by omitting the
excluded modes. We characterize all admissible constants, equality,
and the exact Rayleigh quotient on every eigenspace. The criterion
does not require assuming the spectrum simple.
-/

namespace OMA.S_mo_377690

theorem main : ∀ {I : Type} (e : I → ℝ) (b : ℝ),
    ((∀ (f : I → ℝ) (N E : ℝ), HasSum (fun i => f i ^ 2) N →
        HasSum (fun i => e i * f i ^ 2) E → b*N ≤ E) ↔ ∀ i, b ≤ e i) ∧
    ∀ (f : I → ℝ) (N E : ℝ), HasSum (fun i => f i ^ 2) N →
      HasSum (fun i => e i * f i ^ 2) E →
      ((∀ i, b ≤ e i) → (E = b*N ↔ ∀ i, f i ≠ 0 → e i = b)) ∧
      (∀ a, (∀ i, f i ≠ 0 → e i = a) → E = a*N) := by
  sorry

end OMA.S_mo_377690
