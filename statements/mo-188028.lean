import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith

/-!
# L² time derivative of the Dirichlet p-heat solution
Source: https://mathoverflow.net/questions/188028

Yes for every p>1 with the given finite-energy initial value and
f in space-time L². Use zero-trace tests. A way to avoid testing a
weak equation with an as yet uncontrolled derivative is implicit Euler.

Here X=W₀^{1,p}∩L², j includes it into H=L²(Ω), J=∫|grad u|^p/p.
Use n+1 equal steps h, cell averages F and discrete velocities v.
The subgradient inequality below follows by minimizing
J(z)+‖jz-ju_prev‖²/(2h)−⟪F,jz⟫. The bound B on the discrete forcing
sums is ‖f‖² by Jensen. W is the piecewise constant velocity in
Y=L²((0,T)×Ω). D is the test subspace there and T is the distribution
∂t u, equivalently f+Δ_p u by the weak equation.

Use the usual convergence of the implicit Euler interpolants for the
convex energy (e.g. the nonlinear semigroup exponential formula for
constant-in-time forcing as in the post). Only convergence against
derivatives of smooth tests is required here, expressed by the final
pairing limit after integration by parts. No strong convergence or
a priori L² bound on the velocities is used. We prove that T has
an L² representative with squared norm at most 2 J(u₀)+B. Hence
Δ_p u also has an L² representative and the equation holds a.e.
This concerns distributional divergence, not classical Hessians.
-/

open Filter
open scoped RealInnerProductSpace Topology
namespace OMA.S_mo_188028

theorem main : ∀ {X H Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (j : X → H) (J : X → ℝ) (u₀ : X) (U : ℕ → ℕ → X)
    (F v : ℕ → ℕ → H) (h : ℕ → ℝ) (W : ℕ → Y)
    (D : Submodule ℝ Y) (T : D →ₗ[ℝ] ℝ) (B : ℝ),
    0 ≤ B → (∀ x, 0 ≤ J x) → (∀ n, U n 0 = u₀) → (∀ n, 0 < h n) →
    (∀ n k, k ≤ n → j (U n (k+1)) - j (U n k) = h n • v n k) →
    (∀ n k, k ≤ n → ∀ z, J (U n (k+1)) +
      ⟪F n k - v n k, j z - j (U n (k+1))⟫ ≤ J z) →
    (∀ n, ∑ k ∈ Finset.range (n+1), h n * ‖F n k‖^2 ≤ B) →
    (∀ n, ‖W n‖^2 = ∑ k ∈ Finset.range (n+1), h n * ‖v n k‖^2) →
    (∀ z : D, Tendsto (fun n => ⟪W n,z.val⟫) atTop (𝓝 (T z))) →
    ∃ w : Y, ‖w‖^2 ≤ 2*J u₀+B ∧ ∀ z : D, T z = ⟪w,z.val⟫ := by
  sorry

end OMA.S_mo_188028
