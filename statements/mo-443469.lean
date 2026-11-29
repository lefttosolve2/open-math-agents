import Mathlib

/-!
# Higher-order convexity through forward differences

Source: https://mathoverflow.net/questions/443469

Question (MathOverflow 443469). For `f ∈ C^∞(ℝ)`, `f' ≥ 0` holds iff `f` is monotone, and
`f'' ≥ 0` holds iff `f` is convex; both conditions make sense for an arbitrary real function.
For `n > 2`, is there a condition `C(n, f)`, meaningful for any real function, such that
`f^(n) ≥ 0` iff `C(n, f)`?

`main` states the answer posted on the question: `C(n, f)` can be taken to be
`Δ_h^n f ≥ 0` for every step `h > 0`, where `Δ_h f (x) = f (x + h) - f x` is the forward
difference (`fwdDiff h`), iterated `n` times.

Conventions:
* `C^∞` is `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`, and `f^(n)` is `iteratedDeriv n f`.
-/

namespace OMA.S_mo_443469

/-- For a smooth `f : ℝ → ℝ`, `f^(n) ≥ 0` everywhere iff every `n`-th forward difference
`Δ_h^n f` with step `h > 0` is nonnegative everywhere. -/
theorem main :
    ∀ (n : ℕ) (f : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      ((∀ x, 0 ≤ iteratedDeriv n f x) ↔
        ∀ h : ℝ, 0 < h → ∀ x, 0 ≤ (fwdDiff h)^[n] f x) := by
  sorry

end OMA.S_mo_443469
