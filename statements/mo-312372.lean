import Mathlib

/-!
# MathOverflow 312372: Optimum frequency estimation over a Rayleigh fading channel

Source: https://mathoverflow.net/questions/312372
Credit: @YevhenDiachenko0

The question asks how to carry out the averaging over the complex amplitude `A` in eq. (4-11)
of the cited book, whose stated outcome is `P(r_c | Δf, θ_c) = C_3 exp(C_4 |Y|^2 / (2σ^2))`
with constants `C_3`, `C_4`. We state that outcome. The conditional density is
`C_0 exp(-(1/(2σ^2)) Z)` with `Z = Σ_{k<N} |r_c[k]|^2 - 2 Re(Y A e^{-jθ_c}) + Σ_{k<N} |A|^2`
(the source shows the exponent as `1(1/2σ^2)Z`, a garbled minus sign: it is the Gaussian
likelihood of the book's derivation). `A = ρ e^{jφ}` with `ρ` Rayleigh distributed with scale
`s` (density `ρ/s^2 exp(-ρ^2/(2s^2))` on `(0,∞)`) and `φ` independent and uniform on `(-π, π)`
(density `1/(2π)`), so the average is the integral over `(ρ, φ) ∈ (0,∞) × (-π, π)` below.
The quantity `Y` of eq. (4-4) is the only place where `Δf` enters, so we let `Y` be any complex
number; the constants `C_3`, `C_4` may depend on `σ, s, C_0, N, r_c` but not on `Y` or `θ_c`.
-/

namespace OMA.S_mo_312372

open Real Complex MeasureTheory

theorem main : ∀ (σ s C0 : ℝ) (N : ℕ) (r : Fin N → ℂ), 0 < σ → 0 < s →
    ∃ C3 C4 : ℝ, ∀ (Y : ℂ) (θc : ℝ),
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        C0 * Real.exp (-(1 / (2 * σ ^ 2)) *
            ((∑ k, ‖r k‖ ^ 2)
              - 2 * (Y * ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I))
                  * Complex.exp (-(θc * Complex.I))).re
              + ∑ _k : Fin N, ‖(p.1 : ℂ) * Complex.exp (p.2 * Complex.I)‖ ^ 2))
          * (p.1 / s ^ 2 * Real.exp (-p.1 ^ 2 / (2 * s ^ 2))) * (1 / (2 * π)))
        = C3 * Real.exp (C4 / (2 * σ ^ 2) * ‖Y‖ ^ 2) := by
  sorry

end OMA.S_mo_312372
