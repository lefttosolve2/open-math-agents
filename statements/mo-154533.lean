import Mathlib

/-!
# Question concerning Mellin transforms

Source: https://mathoverflow.net/questions/154533
Credit: @bufoproover

Suppose `‖φ(σ ± iy)‖ < C exp((π / 2) |y|)` in the open strip
`a < σ < b`, where `a` and `b` may be infinite. The inequality is
a bound on the complex modulus, with one real constant `C > 0` for
every real `σ` in the strip and every real `y`. Allowing all real `y`
accounts for both signs. The value `φ(0)` is given. The point `0`
need not belong to the strip, and no holomorphy, analytic continuation,
or growth bound outside the strip is assumed.

Choose any real `σ` in the strip. For each real `x > 0`, take as given
that the integral of `Γ(s) φ(s) x^(-s)` upward along the line
`Re s = σ`, multiplied by `1 / (2πi)`, converges to `g(x)`.
The power uses the real logarithm of the positive base. Substituting
`s = σ + it` cancels the `i` from `ds` against the `i` in the
normalization. Convergence means that the real-parameter integrand is
integrable on every bounded interval and that the normalized truncated
integrals tend to `g(x)` as the two endpoints tend independently to
`-∞` and `+∞`, not merely in the principal value sense.

The source reports the limit formula in special cases, such as
`a = -∞` or when similar bounds hold to the left of `a`, and asks
whether it holds for any strip. The conjectured answer is that
`g(x)` tends to `φ(0)` as `x` tends to zero through positive reals.
-/

namespace OMA.S_mo_154533

open Filter MeasureTheory intervalIntegral

theorem main :
    ∀ (a b : EReal), a < b →
    ∀ (φ : ℂ → ℂ),
      (∃ C : ℝ, 0 < C ∧
        ∀ σ : ℝ, a < (σ : EReal) → (σ : EReal) < b →
          ∀ y : ℝ,
            ‖φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ <
              C * Real.exp ((Real.pi / 2) * |y|)) →
      ∀ σ : ℝ, a < (σ : EReal) → (σ : EReal) < b →
        ∀ g : ℝ → ℂ,
          (∀ x : ℝ, 0 < x →
            let f : ℝ → ℂ := fun t =>
              let s := (σ : ℂ) + (t : ℂ) * Complex.I
              Complex.Gamma s * φ s * Complex.cpow (x : ℂ) (-s)
            (∀ u v : ℝ, IntervalIntegrable f volume u v) ∧
              Tendsto
                (fun p : ℝ × ℝ =>
                  ((2 : ℂ) * (Real.pi : ℂ))⁻¹ * (∫ t in p.1..p.2, f t))
                ((atBot : Filter ℝ) ×ˢ (atTop : Filter ℝ))
                (nhds (g x))) →
          Tendsto g (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (φ 0)) := by
  sorry

end OMA.S_mo_154533
