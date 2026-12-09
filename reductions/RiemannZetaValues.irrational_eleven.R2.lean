import FormalConjectures.Wikipedia.RiemannZetaValues

-- Reduction RiemannZetaValues.irrational_eleven.R2 of irrationality of ζ(11)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Real-Series Identity, Non-Integrality (`1 < ζ(11) < 2`), & Apéry Criterion Reduction of `ζ(11)`

Eliminates `ℂ`, `riemannZeta`, and `Irrational` from `RiemannZetaValues.irrational_eleven`:
1. `H1`: Proves `riemannZeta 11 = ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 11) : ℂ)`, proves
   `1 < ∑' k, 1 / (k + 1)^11 < 2` (so `ζ(11) ∉ ℤ`), and proves the Apéry/Dirichlet linear-form
   irrationality criterion.
2. `H2`: Real linear-form approximation core for `∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 11`.
-/

namespace OMA.R_RiemannZetaValues_irrational_eleven_R2

/-- Real-series identity for `riemannZeta 11`, strict `(1, 2)` enclosure, and Apéry criterion. -/
def H1 : Prop :=
  riemannZeta 11 = ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 11 : ℝ) : ℂ) ∧
  1 < ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 11 ∧
  ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 11 < 2 ∧
  (∀ x : ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ (q : ℕ) (p : ℤ), 0 < q ∧ 0 < |(q : ℝ) * x - (p : ℝ)| ∧
      |(q : ℝ) * x - (p : ℝ)| < ε) →
    Irrational x)

/-- Real linear-form approximation core for `ζ_ℝ(11)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧
      0 < |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 11) - (p : ℝ)| ∧
      |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 11) - (p : ℝ)| < ε

theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_eleven := by
  rintro ⟨heq, _, _, hapery⟩ hcore
  exact ⟨∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 11, hapery _ hcore, heq⟩

end OMA.R_RiemannZetaValues_irrational_eleven_R2
