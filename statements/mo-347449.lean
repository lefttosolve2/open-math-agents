import Mathlib

/-!
# The differential of a flow at a zero of the vector field is the exponential of the linearization

Source: https://mathoverflow.net/questions/347449

In his reading of Kosniowski's paper on the holomorphic Lefschetz formula, the asker wants to know why,
for a vector field `A` with a zero at `P` and flow `g_t = exp(tA)`, the differential `d g_t` at `P`
equals `exp(t L_P(A))`, where `L_P(A)` is the linearization of `A` at its zero.

We prove this in a chart: on a finite-dimensional real normed space `E`, let `v : E → E` be a `C^1`
vector field with `v p = 0`, and let `φ : ℝ → E → E` be a (global) flow of `v`, that is
`φ 0 x = x` and `s ↦ φ s x` is an integral curve of `v` through `x` for every `x`.  Then for every
time `t`, the map `φ t` is differentiable at `p` and its differential is the operator exponential
`exp (t • fderiv ℝ v p)` of the linearization `fderiv ℝ v p` of `v` at its zero.
No differentiability of the flow in the initial condition is assumed.
-/

namespace OMA.S_mo_347449

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E → E), ContDiff ℝ 1 v → ∀ p : E, v p = 0 →
    ∀ φ : ℝ → E → E, (∀ x, φ 0 x = x) →
    (∀ x t, HasDerivAt (fun s => φ s x) (v (φ t x)) t) →
    ∀ t : ℝ, HasFDerivAt (φ t) (NormedSpace.exp (t • fderiv ℝ v p)) p := by
  sorry

end OMA.S_mo_347449
