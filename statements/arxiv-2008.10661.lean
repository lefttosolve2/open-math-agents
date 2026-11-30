import Mathlib

/-!
# Quadratic expansions of the implicit Quot variables

Noah Arbesfeld, Drew Johnson, Woonam Lim, Dragos Oprea and Rahul
Pandharipande, *The virtual K-theory of Quot schemes of surfaces*,
Lemma 22.
https://arxiv.org/abs/2008.10661

With t = 1 - y, the implicit equations are written after clearing the
displayed denominators. Each branch is regular and zero at q = 0,
coefficientwise in t. The lemma determines the t-expansions through
degree two over the rational function field in q.
-/

namespace OMA.S_arxiv_2008_10661

open PowerSeries

abbrev Coeff := RatFunc ℚ

noncomputable abbrev q : Coeff := RatFunc.X

def vanishesAtQZero (w : PowerSeries Coeff) : Prop :=
  ∀ n : ℕ, ((coeff n w).denom).coeff 0 ≠ 0 ∧ ((coeff n w).num).coeff 0 = 0

theorem main :
    ∀ u v : PowerSeries Coeff,
      vanishesAtQZero u → vanishesAtQZero v →
      u = C (-q) * ((1 - u) * (X + (1 - X) * u)) →
      v * (1 - X) = C (-q) * ((1 - v) * (v - X)) →
      constantCoeff u = 0 ∧ constantCoeff v = 0 ∧
      coeff 1 u = -q / (1 + q) ∧
      coeff 2 u = -q ^ 2 * (2 + q) / (1 + q) ^ 3 ∧
      coeff 1 v = q / (1 + q) ∧
      coeff 2 v = q / (1 + q) ^ 3 := by
  sorry

end OMA.S_arxiv_2008_10661
