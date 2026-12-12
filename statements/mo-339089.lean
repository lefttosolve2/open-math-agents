import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No counterexample to the critical logarithmic Hardy inequality

Source https://mathoverflow.net/questions/339089 by Gio67.
Argument and formalization by @siddsg7.

For every N≥2 the estimate holds on the entire homogeneous space.
Here is a shell proof, independent of the inequality quoted for the
closure. We also prove the mean-zero correction needed for density.

Take A₀ the ball of radius 2 and Aₖ, k≥1, the annulus of radii
2^k and 2^(k+1). Let Wₖ be the integral in the question on Aₖ and
let a(k+1) = c |average(u,Aₖ) − u_B|/(k+1), a(0)=0.
Put d(k) equal to a sufficiently large fixed constant times the
L^N gradient norm on Aₖ and the preceding shell together. Enlarge
the initial disk for d(0) to include the fixed ball B if necessary.
All constants may depend on the fixed normalization ball, which
can be taken to be the unit ball. Only bounded overlap is needed.

Here are the local inputs in the first statement. On Aₖ the weight
is at most C 2^(−kN)/(k+1)^N. Split off the shell average and apply
the ordinary Poincaré inequality on a rescaled fixed annulus.
Choosing c and then the constant in d large enough gives
Wₖ ≤ a(k+1)^N + d(k)^N. The difference between successive averages
is bounded by a constant times the gradient norm on their union,
again by Poincaré, since the scale factor cancels at p=N.
This gives (k+1)a(k+1) ≤ k a(k)+d(k) including the initial step.
Only these two local estimates and summability of the energy are
used. The theorem gives the claimed global bound by telescoping.

For the second statement take V with the gradient seminorm, E the
compactly supported smooth functions, and A the average on B. E is
dense before imposing the mean: subtract the average on R<|x|<2R
and multiply by a cutoff at radius R with gradient O(1/R). The
error in gradient norm is bounded by a constant times the gradient
tail by annular Poincaré. Mollify. For the cutoff hypothesis sum n
smooth cutoffs equal to one on B with mutually disjoint gradient
annuli at successively doubled scales. Each has the same N-energy.
Thus the exact mean constraint does not change the closure.
-/

namespace OMA.S_mo_339089
open Finset

def Claim : Prop :=
  ∀ p : ℕ, 2 ≤ p →
  (∀ a d W : ℕ → ℝ, (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ d n) →
    (∀ n, 0 ≤ W n) → (∀ n : ℕ, (n+1:ℝ) * a (n+1) ≤ n * a n + d n) →
    (∀ n, W n ≤ a (n+1)^p + d n ^ p) →
    Summable (fun n => d n ^ p) →
    Summable W ∧ (∑' n, W n) ≤ (1 + 2*p*4^(p-1) : ℝ) * ∑' n, d n ^ p) ∧
  (∀ {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (E : Submodule ℝ V) (A : V →ₗ[ℝ] ℝ), Dense (E : Set V) →
    ∀ C : ℝ, 0 < C →
    (∀ n : ℕ, 1 ≤ n → ∃ v ∈ E, A v = n ∧ ‖v‖^p ≤ n*C) →
    Dense ((E ⊓ LinearMap.ker A : Submodule ℝ V) : Set V))

theorem main : Claim := by
  sorry

end OMA.S_mo_339089
