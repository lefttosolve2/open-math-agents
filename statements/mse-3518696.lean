import Mathlib

/-!
# Cat quiz: odd likes and even common likes give a perfect matching of cats to bowls

The question: 100 cats and 100 food bowls of 100 different brands; every cat likes an odd number of brands, and any two cats like an even number of brands in common. Show the bowls can be given out so that every cat gets a brand it likes. Stated with `likes c b` meaning cat `c` likes brand `b`: there is a permutation `σ` of `Fin 100` with `likes c (σ c)` for every cat `c`. With `M` the 0/1 matrix of `likes` over `ℤ/2`, the hypotheses say `M Mᵀ = I`, so `det M ≠ 0`; in the Leibniz expansion of `det Mᵀ` some term `∏ M c (σ c)` is nonzero, which is the required assignment.

Source: https://math.stackexchange.com/questions/3518696
-/

namespace OMA.S_mse_3518696

theorem main : ∀ (likes : Fin 100 → Fin 100 → Prop) [DecidableRel likes], (∀ c, Odd (Finset.univ.filter (fun b => likes c b)).card) → (∀ c c', c ≠ c' → Even (Finset.univ.filter (fun b => likes c b ∧ likes c' b)).card) → ∃ σ : Equiv.Perm (Fin 100), ∀ c, likes c (σ c) := by
  sorry

end OMA.S_mse_3518696
