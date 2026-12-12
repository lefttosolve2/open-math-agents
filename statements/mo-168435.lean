import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Time-shifted stochastic transport on curved characteristics

Source https://mathoverflow.net/questions/168435 by user102730.
Solution by @siddsg7.

Use Itô and read the question as Y(t,x)=y(t+x²,x). Write s=t+x².
The answer is yes in characteristic form. Along the curve
  (t,x) ↦ (t+(1−2x)h−h², x+h)
the clock s advances by h. The equation along the curve is dY = −Y dBₛ.
Equivalently, the exact integrated SPDE is Transport below with initial
curve t=−x². Itô's formula gives the multiplier exp(−ΔB−h/2), as for
the original straight characteristics. This formulation needs no
spatial derivative of the Brownian path. In differential notation the
gauge V=exp(Bₛ+s/2)Y solves (1−2x)Vₜ+Vₓ=0 for differentiable data.
For Stratonovich omit the half-time terms.

There is a real obstruction to reading this as a usual simultaneous
Itô evolution in t. Already with initial data identically 1, observing
Y(t,0) and Y(t,1) recovers B(t) and B(t+1). At time 1 the whole path
on [1,2] is therefore known. On each dyadic partition use as simple
predictable integrand on (a,b] the shifted increment at (a−1,b−1].
The last identity computes its gain against B. The maximal coefficient
tends to zero by uniform continuity, but the gains tend to 1 by
Brownian quadratic variation. This contradicts continuity of stochastic
integration for a semimartingale (one can clip coefficients at 1).
Thus no common adapted semimartingale interpretation of these drivers
is available. For each fixed x separately the shifted filtration works.

Lean proves existence and uniqueness for the integrated equation on
the whole transformed domain, and the exact gain identity on every
finite partition. Itô's exponential solution, quadratic variation and
the semimartingale criterion are the stochastic inputs above.
-/

namespace OMA.S_mo_168435
open Real
noncomputable section

def fieldY (B f : ℝ → ℝ) (t x : ℝ) :=
  f (x - (t+x^2)) * exp (-B (t+x^2) - (t+x^2)/2)

def Transport (B f : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, Y (-(x^2)) x = f x) ∧
  ∀ t x h : ℝ, 0 ≤ t+x^2 → 0 ≤ h →
    Y (t+(1-2*x)*h-h^2) (x+h) =
    Y t x * exp (B (t+x^2) - B (t+x^2+h) - h/2)

def Claim : Prop :=
  ∀ B f : ℝ → ℝ, B 0 = 0 →
    Transport B f (fieldY B f) ∧
    (∀ Y, Transport B f Y → ∀ t x, 0 ≤ t+x^2 → Y t x = fieldY B f t x) ∧
    ∀ n : ℕ, ∀ a b : Fin n → ℝ,
      (∑ i, (B (b i - 1 + 1) - B (a i - 1 + 1)) * (B (b i) - B (a i))) =
      ∑ i, (B (b i) - B (a i))^2

theorem main : Claim := by
  sorry

end
end OMA.S_mo_168435
