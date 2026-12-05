import FormalConjectures.ErdosProblems.«50»

-- Reduction Erdos50.erdos_50.R3 of Erdős Problem 50 (Schoenberg distribution derivative)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Boundary, Monotonicity & Shrinking-Interval Secant Reduction of Erdős Problem 50

Reduces `Erdos50.erdos_50` by eliminating `HasDerivWithinAt`:
1. `H1`: **Distribution Structure & One-Sided Linear-Density Extraction** — for any `f` satisfying
   `IsDistributionOfPhiRatio f`:
   (a) `f 0 = 0`, `f 1 = 1`, and `MonotoneOn f (Icc 0 1)`;
   (b) if `x ∈ Icc 0 1`, `y > 0`, and `HasDerivWithinAt f y (Icc 0 1) x`, then there exists `δ > 0`
       such that either (`x < 1` and `∀ h ∈ Ioo 0 δ, x + h ≤ 1 → (y / 2) * h ≤ f (x + h) - f x`)
       or (`0 < x` and `∀ h ∈ Ioo 0 δ, 0 ≤ x - h → (y / 2) * h ≤ f x - f (x - h)`).
2. `H2`: **No Linear-Growth Secant Window Core** — for any `f` with `IsDistributionOfPhiRatio f`,
   no `x ∈ Icc 0 1` and `c > 0` admit `δ > 0` giving a one-sided linear lower bound
   `c * h ≤ f (x + h) - f x` (or `c * h ≤ f x - f (x - h)`) for all `h ∈ Ioo 0 δ` inside `[0, 1]`.
-/

namespace OMA.R_Erdos50_erdos_50_R3

open Filter Set
open scoped Nat

/-- Structural properties of `IsDistributionOfPhiRatio f` plus extraction of a one-sided linear
secant lower bound from `HasDerivWithinAt f y (Icc 0 1) x` with `y > 0`. -/
def H1 : Prop :=
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f →
    f 0 = 0 ∧ f 1 = 1 ∧ MonotoneOn f (Icc 0 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y > 0, HasDerivWithinAt f y (Icc 0 1) x →
      ∃ δ > 0,
        (x < 1 ∧ ∀ h ∈ Ioo 0 δ, x + h ≤ 1 → (y / 2) * h ≤ f (x + h) - f x) ∨
        (0 < x ∧ ∀ h ∈ Ioo 0 δ, 0 ≤ x - h → (y / 2) * h ≤ f x - f (x - h)))

/-- Derivative-free core: no point `x ∈ [0, 1]` has a uniform one-sided linear lower bound on
increments of the Schoenberg distribution `f`. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f →
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ c > (0 : ℝ), ∀ δ > (0 : ℝ),
      ¬ ((x < 1 ∧ ∀ h ∈ Ioo 0 δ, x + h ≤ 1 → c * h ≤ f (x + h) - f x) ∨
         (0 < x ∧ ∀ h ∈ Ioo 0 δ, 0 ≤ x - h → c * h ≤ f x - f (x - h)))

theorem main : H1 → H2 → type_of% @Erdos50.erdos_50 := by
  intro h1 h2 f hf
  rintro ⟨x, hx, y, hy, hderiv⟩
  obtain ⟨_, _, _, hsec⟩ := h1 f hf
  obtain ⟨δ, hδ, hor⟩ := hsec x hx y hy hderiv
  exact h2 f hf x hx (y / 2) (by linarith) δ hδ hor

end OMA.R_Erdos50_erdos_50_R3
