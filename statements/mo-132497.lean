import Mathlib

/-!
# Similarity solutions of the imaginary time Benjamin--Ono equation

Source: https://mathoverflow.net/questions/132497
Credit: @SirMacke

The similarity ansatz `u(x,t) = t^{-1/2} f(x / √t)` turns the imaginary time Benjamin--Ono
equation `u_t - i u u_x - i u_{H,xx} = 0` into
`z f(z) + i f(z)^2 + 2 i f_H'(z) = const.`,
where `f_H` is the Hilbert transform `f_H(x) = (P/π) ∫ f(y) / (x - y) dy`.
Solutions analytic in the upper or lower half plane are those with `f_H = ∓ i f`
(the source's own characterisation); these reduce to the Riccati equation (Burgers case).

Question: are there non-trivial similarity solutions, i.e. solutions with `f_H ≠ -i f`
and `f_H ≠ i f`?

Conventions chosen (the source gives no function class):
* `f : ℝ → ℂ` is continuous, so every truncated integral below is a genuine integral;
* the principal value is taken symmetrically at the singularity `y = x` and at infinity:
  `f_H x = lim_{ε → 0⁺, R → ∞} (1/π) ∫_{ε < |x - y| < R} f y / (x - y) dy`, and this limit
  must exist at every `x`;
* `f_H` is differentiable and the equation holds at every real `z` for some constant `c`.
-/

namespace OMA.S_mo_132497

open MeasureTheory Filter Topology Complex

/-- `g` is the (principal value) Hilbert transform of `f`:
`g x = lim_{ε → 0⁺, R → ∞} (1/π) ∫_{ε < |x - y| < R} f y / (x - y) dy` for every `x`. -/
def IsHilbertTransform (f g : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, Tendsto
    (fun p : ℝ × ℝ => ((1 / Real.pi : ℝ) : ℂ) *
      ∫ y in {y : ℝ | p.1 < |x - y| ∧ |x - y| < p.2}, f y / ((x - y : ℝ) : ℂ))
    (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (g x))

/-- A similarity solution: `f` continuous with Hilbert transform `fH` (differentiable), and
`z f(z) + i f(z)^2 + 2 i fH'(z) = c` for all real `z`. -/
def IsSimilaritySolution (f fH : ℝ → ℂ) (c : ℂ) : Prop :=
  Continuous f ∧ IsHilbertTransform f fH ∧ Differentiable ℝ fH ∧
    ∀ z : ℝ, (z : ℂ) * f z + I * f z ^ 2 + 2 * I * deriv fH z = c

/-- There is a non-trivial similarity solution: one which is not analytic in the upper or the
lower half plane, i.e. whose Hilbert transform is neither `-i f` nor `i f`. -/
theorem main : ∃ (f fH : ℝ → ℂ) (c : ℂ), IsSimilaritySolution f fH c ∧
    fH ≠ (fun z => -I * f z) ∧ fH ≠ (fun z => I * f z) := by
  sorry

end OMA.S_mo_132497
