import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Stratonovich forward equation
Source: https://mathoverflow.net/questions/456606
See also https://mathoverflow.net/a/456626.

Fix time and suppress it in the notation. With noise intensity 2B, the
Stratonovich generator acts on tests as μ f' + B σ (σ f')'. This is
the usual Stratonovich generator rule, or equivalently the Itô rule
in the question with corrected drift μ + B σ σ'. No differentiation of
white noise is needed. The theorem computes its adjoint in the test
function pairing, with compact support encoded by f = f' = 0 at the two
endpoints of an enclosing interval. The integrability hypotheses also
allow less regular coefficients. The resulting density equation is
∂ₜp = -∂ₓJ, with J = μ p - B σ ∂ₓ(σ p).
-/

open MeasureTheory

namespace OMA.S_mo_456606

theorem main : ∀ (a b B : ℝ) (μ σ p f df ddf dσ dp J dJ : ℝ → ℝ),
    (∀ x, HasDerivAt σ (dσ x) x) → (∀ x, HasDerivAt p (dp x) x) →
    (∀ x, HasDerivAt f (df x) x) → (∀ x, HasDerivAt df (ddf x) x) →
    (∀ x, J x = μ x * p x - B * σ x * (dσ x * p x + σ x * dp x)) →
    (∀ x, HasDerivAt J (dJ x) x) →
    f a = 0 → f b = 0 → df a = 0 → df b = 0 →
    let L := fun x => μ x * df x + B * σ x * deriv (fun z => σ z * df z) x
    IntervalIntegrable (fun x => L x * p x) volume a b →
    IntervalIntegrable (fun x => f x * (-dJ x)) volume a b →
    (∀ x, L x = (μ x + B * σ x * dσ x) * df x + B * (σ x)^2 * ddf x) ∧
    (∫ x in a..b, L x * p x) = ∫ x in a..b, f x * (-dJ x) := by
  sorry

end OMA.S_mo_456606
