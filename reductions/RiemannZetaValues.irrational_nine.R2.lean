import FormalConjectures.Wikipedia.RiemannZetaValues

-- Reduction RiemannZetaValues.irrational_nine.R2 of irrationality of ζ(9)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Real-Series Identity, Non-Integrality (`1 < ζ(9) < 2`), & Apéry Criterion Reduction of `ζ(9)`

Eliminates `ℂ`, `riemannZeta`, and `Irrational` from `RiemannZetaValues.irrational_nine`:
1. `H1`: Proves `riemannZeta 9 = ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 9) : ℂ)`, proves
   `1 < ∑' k, 1 / (k + 1)^9 < 2` (so `ζ(9) ∉ ℤ`), and proves the Apéry/Dirichlet linear-form
   irrationality criterion.
2. `H2`: Real linear-form approximation core for `∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 9`.
-/

namespace OMA.R_RiemannZetaValues_irrational_nine_R2

/-- Real-series identity for `riemannZeta 9`, strict `(1, 2)` enclosure, and Apéry criterion. -/
def H1 : Prop :=
  riemannZeta 9 = ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 9 : ℝ) : ℂ) ∧
  1 < ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 9 ∧
  ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 9 < 2 ∧
  (∀ x : ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ (q : ℕ) (p : ℤ), 0 < q ∧ 0 < |(q : ℝ) * x - (p : ℝ)| ∧
      |(q : ℝ) * x - (p : ℝ)| < ε) →
    Irrational x)

/-- Real linear-form approximation core for `ζ_ℝ(9)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧
      0 < |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 9) - (p : ℝ)| ∧
      |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 9) - (p : ℝ)| < ε

theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_nine := by
  rintro ⟨heq, _, _, hapery⟩ hcore
  exact ⟨∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 9, hapery _ hcore, heq⟩

end OMA.R_RiemannZetaValues_irrational_nine_R2
