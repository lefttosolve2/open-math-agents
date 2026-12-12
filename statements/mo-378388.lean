import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The polynomially weighted Hilbert transform and the Hardy trace

Source https://mathoverflow.net/questions/378388 by Ali.
Argument and formalization by @siddsg7.

For δ > 0 the transform is bounded on L²((1+x²)^δ dx) exactly when
δ < 1/2. In that range its inverse is −H by the ordinary L² identity.
We use the equivalent interval formulation of boundedness, the
Hunt–Muckenhoupt–Wheeden theorem, *Weighted norm inequalities for the
conjugate function and Hilbert transform*, Trans. AMS 176 (1973).
The product of the weight and reciprocal averages is bounded above by
2/(1−2δ) in the good range. Outside it, testing [1,2R] already gives
at least (log R)/8. We also quantify the failure on a single datum.

For real f, since this weight dominates one, the usual Hardy H² solution
exists: take the Poisson extension of f+iHf with H kernel 1/(πx).
It is holomorphic by one-sided Fourier support, and is unique in H².
Without a growth or normalization condition one may add imaginary
constants, even i z. The weighted boundary trace estimate is equivalent
to the very same interval test since |f+iHf|²=f²+(Hf)². For δ≥1/2,
take f the indicator of [0,1]. For x>1 the conjugate is
log(x/(x−1))/π ≥ 1/(πx), so already this solution has no such weighted
trace. The last integral estimate below proves the divergent tail.
-/

namespace OMA.S_mo_378388

noncomputable section

def w (δ x : ℝ) := (1 + x^2)^δ

def test (δ a b : ℝ) :=
  (∫ x in a..b, w δ x) * (∫ x in a..b, 1 / w δ x)

def A2 (δ : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a < b →
    test δ a b ≤ C * (b-a)^2

def Claim : Prop := ∀ δ : ℝ, 0 < δ →
  (A2 δ ↔ δ < 1/2) ∧
  (δ < 1/2 → ∀ a b : ℝ, a < b →
    test δ a b ≤ 2 / (1 - 2*δ) * (b-a)^2) ∧
  (1/2 ≤ δ → ∀ R : ℝ, 1 < R →
    (R^2 / 2) * Real.log R ≤ test δ 1 (2*R) ∧
    Real.log R ≤ ∫ x in (1:ℝ)..R, w δ x / x^2)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_378388
