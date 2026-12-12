import Mathlib

/-!
# The functions `ζ(s̄)/ζ(1-s) ± ζ(s)/ζ(1-s̄)` and the factor `χ(s)`
Source: https://mathoverflow.net/questions/111199

The asker studies `g_±(s) = ζ(s̄)/ζ(1-s) ± ζ(s)/ζ(1-s̄)` and reports, from numerical exploration:
the zeros `μ` of `g_-` can be computed from `|g_+(s)| - 2|χ(s)| = 0` where
`χ(s) = 2^s π^(s-1) sin(π s/2) Γ(1-s)` is the factor of the functional equation `ζ(s) = χ(s) ζ(1-s)`;
the zeros come in orbits `{μ, 1-μ, μ̄, 1-μ̄}`; and the zeros "vanish without a trace" on `Re s = 1/2`.

The theorem proves these observations (and a little more) rigorously for every `s` that is not a
non-negative integer with `ζ(1-s) ≠ 0` (so that all quotients are honest quotients):
* `g_+(s)` is real, `g_-(s)` is purely imaginary, and `|g_+|² + |g_-|² = 4 |χ(s)|²`;
* `g_-(s) = 0 ↔ |g_+(s)| = 2 |χ(s)|` (the asker's way of computing the `μ`);
* `g_±(s̄) = ± g_±(s)`, and for `ζ(s) ≠ 0`: `g_-(1-s) = 0 ↔ g_-(s) = 0`, `g_+(1-s) = 0 ↔ g_+(s) = 0`
  (so the zero set of `g_-` is invariant under `s ↦ 1-s` and `s ↦ s̄`);
* on the critical line `Re s = 1/2`, `g_-` vanishes identically.
-/

namespace OMA.S_mo_111199

open Complex

/-- the factor `χ(s) = 2^s π^(s-1) sin(π s/2) Γ(1-s)` of the functional equation -/
noncomputable def chi (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2) * Complex.Gamma (1 - s)

/-- `g_+(s) = ζ(s̄)/ζ(1-s) + ζ(s)/ζ(1-s̄)` -/
noncomputable def gPlus (s : ℂ) : ℂ :=
  riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s) +
    riemannZeta s / riemannZeta (1 - starRingEnd ℂ s)

/-- `g_-(s) = ζ(s̄)/ζ(1-s) - ζ(s)/ζ(1-s̄)` -/
noncomputable def gMinus (s : ℂ) : ℂ :=
  riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s) -
    riemannZeta s / riemannZeta (1 - starRingEnd ℂ s)

theorem main : ∀ s : ℂ, (∀ n : ℕ, s ≠ n) → riemannZeta (1 - s) ≠ 0 →
    ((gPlus s).im = 0 ∧ (gMinus s).re = 0 ∧
      ‖gPlus s‖ ^ 2 + ‖gMinus s‖ ^ 2 = 4 * ‖chi s‖ ^ 2) ∧
    (gMinus s = 0 ↔ ‖gPlus s‖ = 2 * ‖chi s‖) ∧
    (gPlus (starRingEnd ℂ s) = gPlus s ∧ gMinus (starRingEnd ℂ s) = - gMinus s) ∧
    (riemannZeta s ≠ 0 →
      ((gMinus (1 - s) = 0 ↔ gMinus s = 0) ∧ (gPlus (1 - s) = 0 ↔ gPlus s = 0))) ∧
    (s.re = 1 / 2 → gMinus s = 0) := by
  sorry

end OMA.S_mo_111199
