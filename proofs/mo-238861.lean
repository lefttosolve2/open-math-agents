import OMAStatements.S_mo_238861

/-!
# Proof for MO 238861

For any `f g : ℝ → ℝ` differentiable at `a`:
1. Skew-symmetry `(f x * g y - f y * g x) / (x - y) = (f y * g x - f x * g y) / (y - x)`
   follows from `(-A) / (-B) = A / B` (including at `x = y`, where both sides are `0`).
2. Rewriting `(f x * g a - f a * g x) / (x - a)` as
   `((f x - f a) / (x - a)) * g a - f a * ((g x - g a) / (x - a))` and applying
   `hasDerivAt_iff_tendsto_slope` yields the limit `deriv f a * g a - f a * deriv g a`
   along `𝓝[≠] a`.
-/

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  refine ⟨fun x y => ?_, ?_⟩
  · rw [← neg_div_neg_eq]
    congr 1 <;> ring
  · have hsf : Tendsto (slope f a) (𝓝[≠] a) (𝓝 (deriv f a)) :=
      hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
    have hsg : Tendsto (slope g a) (𝓝[≠] a) (𝓝 (deriv g a)) :=
      hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt
    have hlim :
        Tendsto (fun x => slope f a x * g a - f a * slope g a x)
          (𝓝[≠] a) (𝓝 (deriv f a * g a - f a * deriv g a)) :=
      (hsf.mul_const (g a)).sub (hsg.const_mul (f a))
    have heq :
        (fun x => slope f a x * g a - f a * slope g a x) =
          fun x => (f x * g a - f a * g x) / (x - a) := by
      funext x
      simp only [slope, smul_eq_mul, vsub_eq_sub, div_eq_mul_inv]
      ring
    simpa [heq] using hlim
