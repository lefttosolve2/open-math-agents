import Mathlib

/-!
# Inverse asymptotics for a primitive of an exponential

Source: https://mathoverflow.net/questions/313176

The proposed inverse asymptotic fails even for `f(t) = (log t)^2`
on a positive tail. If `c > 1` and `exp (f (c*t)) < H t` eventually,
then at the common value `s = H t` the inverse of `exp ∘ f`
is greater than `c*t`. Thus the inverse ratio stays below `1/c`.
-/

namespace OMA.S_mo_313176

open Set Filter
open scoped Topology

theorem main : ∃ (T c : ℝ) (f H : ℝ → ℝ), 0 < T ∧ 1 < c ∧
    StrictConcaveOn ℝ (Ioi T) f ∧
    (∀ t ∈ Ioi T, 0 < deriv f t) ∧
    Tendsto (deriv f) atTop (𝓝 0) ∧
    Tendsto (fun t => t * deriv f t) atTop atTop ∧
    (∀ t ∈ Ioi T, HasDerivAt H (Real.exp (f t)) t) ∧
    StrictMonoOn (Real.exp ∘ f) (Ioi T) ∧ StrictMonoOn H (Ioi T) ∧
    Tendsto (Real.exp ∘ f) atTop atTop ∧ Tendsto H atTop atTop ∧
    ∀ᶠ t in atTop, Real.exp (f (c * t)) < H t := by
  sorry

end OMA.S_mo_313176
