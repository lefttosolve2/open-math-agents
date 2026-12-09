import FormalConjectures.Wikipedia.RiemannZetaValues

-- Reduction RiemannZetaValues.irrational_seven.R2 of irrationality of ζ(7)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Real-Series Identity, Non-Integrality (`1 < ζ(7) < 2`), & Apéry Criterion Reduction of `ζ(7)`

Eliminates `ℂ`, `riemannZeta`, and `Irrational` from `RiemannZetaValues.irrational_seven`:
1. `H1`: Proves `riemannZeta 7 = ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 7) : ℂ)`, proves
   `1 < ∑' k, 1 / (k + 1)^7 < 2` (so `ζ(7) ∉ ℤ`), and proves the Apéry/Dirichlet linear-form
   irrationality criterion.
2. `H2`: Real linear-form approximation core for `∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 7`.
-/

namespace OMA.R_RiemannZetaValues_irrational_seven_R2

/-- Real-series identity for `riemannZeta 7`, strict `(1, 2)` enclosure, and Apéry criterion. -/
def H1 : Prop :=
  riemannZeta 7 = ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 7 : ℝ) : ℂ) ∧
  1 < ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 7 ∧
  ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 7 < 2 ∧
  (∀ x : ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ (q : ℕ) (p : ℤ), 0 < q ∧ 0 < |(q : ℝ) * x - (p : ℝ)| ∧
      |(q : ℝ) * x - (p : ℝ)| < ε) →
    Irrational x)

/-- Real linear-form approximation core for `ζ_ℝ(7)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧
      0 < |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 7) - (p : ℝ)| ∧
      |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 7) - (p : ℝ)| < ε

theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_seven := by
  rintro ⟨heq, _, _, hapery⟩ hcore
  exact ⟨∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 7, hapery _ hcore, heq⟩

end OMA.R_RiemannZetaValues_irrational_seven_R2
