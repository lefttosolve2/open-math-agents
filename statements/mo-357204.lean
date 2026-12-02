import Mathlib

/-!
# MO 357204: limit of the Hankel function for large complex order and fixed real argument

Source: https://mathoverflow.net/questions/357204
Credit: @mjkang-estrella

The question. Fix a real argument `z > 0` and let the order be `ν = r e^{iθ}` with `r > 0` and
`0 ≤ θ < π`. With `J_ν(z) = Σ_k (-1)^k (z/2)^(2k+ν) / (k! Γ(k+ν+1))` and the Hankel function
`H_ν(z) = (J_{-ν}(z) - e^{-iπν} J_ν(z)) / (i sin(πν))` (formula quoted in the question, valid for
`θ ≠ 0`), the asker observed numerically that for `π/3 < θ < π/2`, as `r → ∞`,
`H_ν(z) → 2 J_ν(z) → 2 (z/2)^ν / Γ(ν+1)`, and asked whether this is true analytically.

Translation choices.
* `besselJ ν z` is the series above, with `z` real and positive, `(z/2)^(2k+ν)` the complex power
  of the positive real `z/2`, and division by `Γ(k+ν+1)` (Mathlib's `Complex.Gamma`, which is `0`
  at the poles, so division by it is multiplication by the entire function `1/Γ`, the usual
  convention). `hankel1 ν z` is exactly the asker's formula for `H_ν(z)`.
* Both sides tend to `0` or `∞` as `r → ∞`, so the arrows are read as asymptotic equivalence:
  the ratios `H_ν(z) / (2 J_ν(z))` and `H_ν(z) / (2 (z/2)^ν / Γ(ν+1))` tend to `1` as `r → ∞`
  along the ray `ν = r e^{iθ}`.
* `main` is the asker's claim: for every real `z > 0` and every `θ` with `π/3 < θ < π/2`, both
  ratios tend to `1`.

Status on MathOverflow: unanswered there (no answer was posted); settled here, negatively.
The first ratio stays very close to `1` for moderate `r` (for `z = 2`, `θ = 2π/5` its distance to
`1` is below `10⁻⁹` at `r = 20, 40, 80`), which explains the numerical observation, but it is of
order `10⁹` at `r = 160`: `H_ν/J_ν - 2` behaves like `ν Γ(ν)² (z/2)^(-2ν) / (iπ)`, whose size grows
like `exp(2 r cos θ log r)`, so the first ratio does not tend to `1` for any `θ` in the range.
-/

namespace OMA.S_mo_357204

open Complex Filter Topology

/-- The Bessel function of the first kind `J_ν(z)` for complex order `ν` and real argument `z > 0`,
by its power series. -/
noncomputable def besselJ (ν : ℂ) (z : ℝ) : ℂ :=
  ∑' k : ℕ, (-1) ^ k * ((z : ℂ) / 2) ^ (2 * (k : ℂ) + ν) /
    ((k.factorial : ℂ) * Gamma ((k : ℂ) + ν + 1))

/-- The Hankel function `H_ν(z) = (J_{-ν}(z) - e^{-iπν} J_ν(z)) / (i sin(πν))`, as written in the
question. -/
noncomputable def hankel1 (ν : ℂ) (z : ℝ) : ℂ :=
  (besselJ (-ν) z - exp (-((Real.pi : ℂ) * I * ν)) * besselJ ν z) / (I * sin ((Real.pi : ℂ) * ν))

/-- The asker's claim: for every real `z > 0` and every `θ ∈ (π/3, π/2)`, along `ν = r e^{iθ}`,
`H_ν(z) / (2 J_ν(z)) → 1` and `H_ν(z) / (2 (z/2)^ν / Γ(ν+1)) → 1` as `r → ∞`. -/
theorem main : ∀ z : ℝ, 0 < z → ∀ θ : ℝ, Real.pi / 3 < θ → θ < Real.pi / 2 →
    Tendsto (fun r : ℝ => hankel1 ((r : ℂ) * exp ((θ : ℂ) * I)) z /
        (2 * besselJ ((r : ℂ) * exp ((θ : ℂ) * I)) z)) atTop (𝓝 1) ∧
    Tendsto (fun r : ℝ => hankel1 ((r : ℂ) * exp ((θ : ℂ) * I)) z /
        (2 * (((z : ℂ) / 2) ^ ((r : ℂ) * exp ((θ : ℂ) * I)) /
          Gamma ((r : ℂ) * exp ((θ : ℂ) * I) + 1)))) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_357204
