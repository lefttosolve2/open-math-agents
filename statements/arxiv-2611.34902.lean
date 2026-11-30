import Mathlib

/-!
# Pythagorean pairing of degree three

Source: https://arxiv.org/abs/2611.34902, Corollary 9, by Lorenz Halbeisen,
Norbert Hungerbühler, and Arman Shamsi Zargar.

This formalizes the integer pairing conclusion with the displayed
witnesses. The elliptic-curve point and its order are outside the claim.
The cross-product inequality expresses that the two positive pairs
are not rational multiples of each other.
-/

namespace OMA.S_arxiv_2611_34902

def Pairing (c d e k l : ℤ) : Prop :=
  0 < k ∧ 0 < l ∧ k * e ≠ l * d ∧
  (∃ z : ℤ, k ^ 2 + l ^ 2 = z ^ 2) ∧
  ∃ w : ℤ, w ≠ 0 ∧ (c ^ 3 * k) ^ 2 - (d ^ 3 * l) ^ 2 = w ^ 2

theorem main :
    ∀ c d e : ℤ, 0 < c → 0 < d → 0 < e → c ^ 2 = d ^ 2 + e ^ 2 →
      Pairing c d e (d ^ 2) (2 * c * e) := by
  sorry

end OMA.S_arxiv_2611_34902