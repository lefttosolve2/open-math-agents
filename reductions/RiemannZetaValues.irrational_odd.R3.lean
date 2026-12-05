import FormalConjectures.Wikipedia.RiemannZetaValues

-- Reduction RiemannZetaValues.irrational_odd.R3 of irrationality of ζ(2n+1)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Real-Series Identity, Non-Integrality (`1 < ζ(2n+1) < 2`), & Apéry Criterion Reduction of `ζ(2n+1)`

Eliminates `ℂ`, `riemannZeta`, and `Irrational` from `RiemannZetaValues.irrational_odd`:
1. `H1`: **Real-Series Identity, Strict `(1, 2)` Enclosure & Apéry Linear-Form Criterion** —
   (a) For every `n ≥ 1`, `riemannZeta (2 * n + 1) = ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1) : ℝ) : ℂ)`
       and `1 < ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1) < 2` (in particular `ζ(2n+1) ∉ ℤ`).
   (b) Apéry/Dirichlet linear-form irrationality criterion: if for every `ε > 0` there exist
       `q : ℕ` (`0 < q`) and `p : ℤ` with `0 < |(q : ℝ) * x - (p : ℝ)| < ε`, then `Irrational x`.
2. `H2`: **Real Linear-Form Approximation Core for `∑' k, 1 / (k + 1)^(2n + 1)`** — for every
   `n ≥ 1` and `ε > 0`, existence of `q > 0` and `p : ℤ` with
   `0 < |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) - (p : ℝ)| < ε`.
-/

namespace OMA.R_RiemannZetaValues_irrational_odd_R3

/-- Real-series identity for `riemannZeta (2 * n + 1)`, strict enclosure in `(1, 2)`, and the
Apéry/Dirichlet linear-form irrationality criterion. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n →
    riemannZeta (2 * (n : ℂ) + 1) = ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1) : ℝ) : ℂ) ∧
    1 < ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1) ∧
    ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1) < 2) ∧
  (∀ x : ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ (q : ℕ) (p : ℤ), 0 < q ∧ 0 < |(q : ℝ) * x - (p : ℝ)| ∧
      |(q : ℝ) * x - (p : ℝ)| < ε) →
    Irrational x)

/-- Real linear-form irrationality core for `ζ_ℝ(2n + 1)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧
      0 < |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) - (p : ℝ)| ∧
      |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) - (p : ℝ)| < ε

theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_odd := by
  rintro ⟨hreal, hapery⟩ hcore n hn
  refine ⟨∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1),
    hapery _ (hcore n hn), (hreal n hn).1⟩

end OMA.R_RiemannZetaValues_irrational_odd_R3
