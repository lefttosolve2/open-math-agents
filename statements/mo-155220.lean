import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith

/-!
# Periods and return error for the round half-wave
Source: https://mathoverflow.net/questions/155220
See Willie Wong's comment on the spectrum.

Use dimension n=d+1≥1. For the standard orthonormal harmonic basis Y_{kj}
the distribution kernel at every time is the series of
 exp(i t ω(d,k)) Σ_j Y_{kj}(x) conj(Y_{kj}(y)).
Here j runs through an orthonormal basis of the degree k harmonics.
Pairing against smooth test functions makes the series convergent by
rapid spectral decay. For the displayed PDE in the question replace t by
-t, which gives the same periods. By spectral resolution the exact periods
in units of 2π are precisely the numbers c satisfying Period below.

We classify all periods, then quantify the asymptotic return. For k>0,
the error in turns after time 2π relative to the common phase (-1)^d
is at most d²/(8k). The exact phase for the operator shifted inside the
square root by d²/4 is also computed.
-/

open Real
namespace OMA.S_mo_155220

noncomputable def ω (d k : ℕ) := √((k:ℝ)*(k+d))

def Period (d : ℕ) (c : ℝ) : Prop := ∀ k, ∃ z : ℤ, c * ω d k = z

theorem main : (∀ (d : ℕ) (c : ℝ), Period d c ↔
    c = 0 ∨ (d = 0 ∧ ∃ z : ℤ, c = z)) ∧
    ∀ d k : ℕ, 0 < k →
    √((k:ℝ)*(k+d)+(d:ℝ)^2/4) = k+(d:ℝ)/2 ∧
    0 ≤ k+(d:ℝ)/2-ω d k ∧ k+(d:ℝ)/2-ω d k ≤ (d:ℝ)^2/(8*k) := by
  sorry

end OMA.S_mo_155220
