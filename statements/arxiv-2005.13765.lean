import Mathlib

/-!
# The Breit-Wigner series for noncompactly supported potentials on the line

Source: https://arxiv.org/abs/2005.13765
Credit: @SirMacke

Conjecture 1.4 (Backus). Let `V` be a super-exponentially decreasing potential. The Breit-Wigner
series `B(V) = - ∑_{λ ∈ Res V \ 0} Im λ / |λ|^2` converges if and only if `V` is compactly supported.

Modelling choices (the source defines resonances as poles of the continued resolvent of
`-D^2 + V`, equivalently, for super-exponentially decreasing `V`, as zeros of a Fredholm
determinant, counted with multiplicity):
* `V : ℝ → ℂ` is measurable (complex-valued potentials allowed) with `|V x| ≲_N e^{-N|x|}` for all `N`.
* For `λ ≠ 0` the Jost solutions `f₊(λ,·)`, `f₋(λ,·)` of `-u'' + V u = λ² u` are the solutions of the
  Volterra integral equations below (`f₊ ~ e^{iλx}` at `+∞`, `f₋ ~ e^{-iλx}` at `-∞`); they are entire in `λ`.
  They are taken as given families satisfying these equations (they exist and are unique).
* The resonances in `ℂ \ {0}` are the zeros of the Wronskian `W(λ) = f₊ f₋' - f₊' f₋`, with multiplicity the
  order of vanishing of `W`. The zero resonance is excluded, as in Definition 1.2.
* "Converges" is read as unconditional (= absolute) summability of the family indexed by `ℂ`
  (term `ord_λ W · Im λ/|λ|²`; the term at `0` is `0`).
* "Compactly supported" is read up to null sets (resonances do not see null sets): `V = 0` a.e. outside `[-R,R]`.
-/

namespace OMA.S_arxiv_2005_13765

open Complex MeasureTheory Set

/-- `f` is the Jost solution at `+∞` for frequency `l ≠ 0`:
`f x = e^{ilx} + ∫_x^∞ sin(l(y-x))/l · V y · f y dy`, with `f(x) e^{-ilx}` bounded on `[0,∞)`. -/
def IsJostPlus (V : ℝ → ℂ) (l : ℂ) (f : ℝ → ℂ) : Prop :=
  (∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → ‖f x * cexp (-(I * l * x))‖ ≤ C) ∧
  ∀ x : ℝ,
    IntegrableOn (fun y : ℝ => Complex.sin (l * (y - x)) / l * V y * f y) (Ioi x) volume ∧
    f x = cexp (I * l * x) + ∫ y in Ioi x, Complex.sin (l * (y - x)) / l * V y * f y

/-- `f` is the Jost solution at `-∞` for frequency `l ≠ 0`:
`f x = e^{-ilx} + ∫_{-∞}^x sin(l(x-y))/l · V y · f y dy`, with `f(x) e^{ilx}` bounded on `(-∞,0]`. -/
def IsJostMinus (V : ℝ → ℂ) (l : ℂ) (f : ℝ → ℂ) : Prop :=
  (∃ C : ℝ, ∀ x : ℝ, x ≤ 0 → ‖f x * cexp (I * l * x)‖ ≤ C) ∧
  ∀ x : ℝ,
    IntegrableOn (fun y : ℝ => Complex.sin (l * (x - y)) / l * V y * f y) (Iio x) volume ∧
    f x = cexp (-(I * l * x)) + ∫ y in Iio x, Complex.sin (l * (x - y)) / l * V y * f y

theorem main : ∀ (V : ℝ → ℂ), Measurable V →
    (∀ N : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖V x‖ ≤ C * Real.exp (-(N : ℝ) * |x|)) →
    ∀ (jp jm : ℂ → ℝ → ℂ),
      (∀ l : ℂ, l ≠ 0 → IsJostPlus V l (jp l)) →
      (∀ l : ℂ, l ≠ 0 → IsJostMinus V l (jm l)) →
      let W : ℂ → ℂ := fun l => jp l 0 * deriv (jm l) 0 - deriv (jp l) 0 * jm l 0
      Summable (fun l : ℂ => (analyticOrderNatAt W l : ℝ) * (l.im / ‖l‖ ^ 2)) ↔
        ∃ R : ℝ, ∀ᵐ x : ℝ ∂volume, R < |x| → V x = 0 := by
  sorry

end OMA.S_arxiv_2005_13765
