import Mathlib

/-!
# The telescoping carry identity
Markus Lohrey, Lemma 7: local digit-and-carry equations imply the global
sum equation. This formalizes the algebraic telescoping step of the reverse
implication, for arbitrary integer digit sums, target digits, carries, and
base. The digit bounds and the converse construction are not asserted.

Source: https://arxiv.org/abs/2611.27244, Lemma 7
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_27244

theorem main : ∀ (B : ℤ) (ℓ : ℕ) (s t c : ℕ → ℤ),
    c 0 = 0 → c ℓ = 0 →
    (∀ p < ℓ, s p+c p = t p+B*c (p+1)) →
    (∑ p ∈ Finset.range ℓ, s p*B^p) = ∑ p ∈ Finset.range ℓ, t p*B^p := by sorry

end OMA.S_arxiv_2611_27244