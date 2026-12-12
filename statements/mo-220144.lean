import Mathlib

/-!
# An inverse Mellin transform for the exponential of digamma

Source: https://mathoverflow.net/questions/220144
Credit: @treybeathard-jpg

The positive convolution construction is from desk result #840590.
See also formalization plan #1774539.

For real p > 0 this is a nonnegative density on (0,1), given by an explicit convergent
series of ordinary integrals. Its Mellin transform is exp(−p ψ(s)) on Re(s) > 0,
with the usual digamma function.
-/

namespace OMA.S_mo_220144

open MeasureTheory Set

/-- The bounded kernel in the Binet representation of the digamma function. -/
noncomputable def binetKernel (t : ℝ) : ℝ :=
  1 / (1 - Real.exp (-t)) - 1 / t

/-- The first term is the gamma kernel and each successor is one forward convolution. -/
noncomputable def convolutionTerm (p : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => t ^ (p - 1) / Real.Gamma p
  | n + 1 => posConvolution (convolutionTerm p n) binetKernel (ContinuousLinearMap.mul ℝ ℝ)

/-- The inverse Mellin density obtained from the positive convolution series. -/
noncomputable def inverseDensity (p x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    ∑' n : ℕ, (p ^ n / (n.factorial : ℝ)) * convolutionTerm p n (-Real.log x)
  else 0

/-- The explicit inverse density is nonnegative and supported on the unit interval.
Its defining series converges for every positive logarithmic argument, and its Mellin
transform agrees with the given expression throughout the open right half-plane. -/
theorem main : ∀ p : ℝ, 0 < p →
    (∀ t : ℝ, 0 < t →
      Summable (fun n : ℕ => (p ^ n / (n.factorial : ℝ)) * convolutionTerm p n t)) ∧
    (∀ x : ℝ, 0 ≤ inverseDensity p x) ∧
    (∀ x : ℝ, x ∉ Ioo (0 : ℝ) 1 → inverseDensity p x = 0) ∧
    ∀ s : ℂ, 0 < s.re →
      HasMellin (fun x : ℝ => (inverseDensity p x : ℂ)) s
        (Complex.exp (-(p : ℂ) * Complex.digamma s)) := by
  sorry

end OMA.S_mo_220144
