import Mathlib

/-!
# If deg f, deg g < deg p and f + ⟨p⟩ = g + ⟨p⟩, then f = g

The question: if `deg f < deg p`, `deg g < deg p` and `f + ⟨p⟩ = g + ⟨p⟩`, show that `f = g`. Stated for polynomials over a field, cosets as images in the quotient by the ideal `⟨p⟩`. Equal cosets mean `p ∣ f − g`, and `deg(f − g) < deg p`, so `f − g = 0`.

Source: https://math.stackexchange.com/questions/1010947
-/

namespace OMA.S_mse_1010947

theorem main : ∀ (K : Type) [Field K] (p f g : Polynomial K), f.degree < p.degree → g.degree < p.degree → Ideal.Quotient.mk (Ideal.span {p}) f = Ideal.Quotient.mk (Ideal.span {p}) g → f = g := by
  sorry

end OMA.S_mse_1010947
