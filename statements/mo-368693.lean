import Mathlib

/-!
MathOverflow 368693, Entire function which modulus grows only along the real axis
Source: https://mathoverflow.net/questions/368693

The question asks whether the modulus of an entire function can decay along
every ray except the positive real ray. It also asks for decay outside a
parabolic region where the real part exceeds a positive multiple of the
square of the imaginary part. A nonzero complex number specifies a ray
through multiplication by a positive real parameter. Decay outside the
parabola means the modulus tends uniformly to zero there as the norm of
the argument tends to infinity. The function grows along the positive ray.

No answer was posted on MathOverflow, but the question was already answered
there in substance: the first comment, by Alexandre Eremenko, points to the
earlier MathOverflow question 190837 (entire function bounded at every line)
and says this question was answered there (an entire function decaying along
rays); the asker thanked him for the reference. The present pair gives its
own kernel-checked construction for the exact claims asked here.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_368693

open Filter
open scoped Topology

theorem main : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    Tendsto (fun r : ℝ => ‖f (r : ℂ)‖) atTop atTop ∧
    (∀ w : ℂ, w ≠ 0 → ¬ (w.im = 0 ∧ 0 < w.re) →
      Tendsto (fun r : ℝ => ‖f ((r : ℂ) * w)‖) atTop (𝓝 0)) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ z : ℂ, R ≤ ‖z‖ → z.re ≤ a * z.im ^ 2 → ‖f z‖ < ε := by
  sorry

end OMA.S_mo_368693
