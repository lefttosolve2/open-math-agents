import Mathlib

/-!
# Absorption of a product with sublinear total exponent

Alessandro Columbu, Rafael Diaz Fuentes, and Silvia Frassu,
*Uniform-in-time boundedness in a class of local and nonlocal nonlinear
attraction-repulsion chemotaxis models with logistics*, Lemma 3.1.
https://arxiv.org/abs/2311.06526

When the sum of the two positive exponents is less than one, their product is bounded
by any positive multiple of the sum of the bases plus a uniform positive constant.
-/

namespace OMA.S_arxiv_2311_06526

theorem main :
    ∀ (d₁ d₂ : ℝ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd : d₁ + d₂ < 1)
    (ε : ℝ) (hε : 0 < ε),
    ∃ c > 0, ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → A ^ d₁ * B ^ d₂ ≤ ε * (A + B) + c := by
  sorry

end OMA.S_arxiv_2311_06526
