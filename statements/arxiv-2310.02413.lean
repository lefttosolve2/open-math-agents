import Mathlib

/-!
# Irreducibility of the affine cyclic spectral polynomial

Kuntal Banerjee and Steven Rayan, *A generalized spectral correspondence*,
the polynomial irreducibility assertion proved in Lemma 7.4.
https://arxiv.org/abs/2310.02413

A simple root x₀ of the affine polynomial s means that X − x₀ divides s
but its square does not. The cyclic spectral polynomial Yʳ − s(X)
is then irreducible in ℂ[X][Y] for every r ≥ 2.
-/

namespace OMA.S_arxiv_2310_02413

open Polynomial

theorem main :
    ∀ (r : ℕ), 2 ≤ r → ∀ (s : Polynomial ℂ) (x₀ : ℂ),
      (X - C x₀ ∣ s) → ¬ ((X - C x₀) ^ 2 ∣ s) →
    Irreducible ((X : Polynomial (Polynomial ℂ)) ^ r - C s) := by
  sorry

end OMA.S_arxiv_2310_02413
