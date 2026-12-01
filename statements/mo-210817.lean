import Mathlib

/-! # Generalization of Pitt's theorem
Source: https://mathoverflow.net/questions/210817
A bounded chirp multiplier is a counterexample, for every admissible pair of exponents.
-/
namespace OMA.S_mo_210817
open MeasureTheory

noncomputable def chirp (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ)^2 / 2)
noncomputable def test (y : ℝ) : ℂ := (Set.Icc (1 : ℝ) 2).indicator (fun y => Complex.exp (-Complex.I * (y : ℂ)^2 / 2)) y
noncomputable def transform (a f : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * a (x+y) * f y

theorem main : ∀ p q b : ℝ, 1 < p → p ≤ q → 0 < b → b < (p-1)/p →
    let β := 1-1/p-1/q-b
    β < 0 →
    (Continuous chirp ∧ (∀ t, ‖chirp t‖ = 1)) ∧ Measurable test ∧
    Integrable (fun y : ℝ => ‖test y‖ ^ p * |y| ^ (b*p)) ∧
    (∀ x : ℝ, Integrable (fun y : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * chirp (x+y) * test y)) ∧
    (∀ x, ‖transform chirp test x‖ = 1) ∧
    ¬ Integrable (fun x : ℝ => ‖transform chirp test x‖ ^ q * |x| ^ (β*q)) := by sorry

end OMA.S_mo_210817
