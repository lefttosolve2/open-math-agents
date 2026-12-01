import Mathlib

/-!
# The integral inequality

Source: https://mathoverflow.net/questions/121416
Credit: @jaredwilder

READING CHOICES:
- The first question asks for one absolute constant C valid for ALL entire
  functions of exponential type and ALL real center points a.
- Entire means complex differentiable at every complex argument.
- Exponential type means global growth bounded by M exp(τ |z|), with M
  positive and τ nonnegative; no uniform type bound was given in the source.
- The integral is the Lebesgue integral on the real interval of length one.
- No polynomial restriction is added to the quantifiers; the comments prefer
  nonpolynomial witnesses, and such witnesses are available.
- This formulation isolates the first absolute-constant question, and
  does not claim to settle the stronger question with C depending on f.
-/

namespace OMA.S_mo_121416

def EntireExponentialType (f : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, DifferentiableAt ℂ f z) ∧
  ∃ (M τ : ℝ), 0 < M ∧ 0 ≤ τ ∧
    ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (τ * ‖z‖)

theorem main :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : ℂ → ℂ), EntireExponentialType f →
      ∀ a : ℝ,
        ‖f (a : ℂ)‖ ≤
          C * (∫ x in (a - 1 / 2)..(a + 1 / 2), ‖f (x : ℂ)‖) := by
  sorry

end OMA.S_mo_121416
