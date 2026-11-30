import Mathlib

/-!
# Two polynomial identities in a two-dimensional right-symmetric algebra

Source: https://arxiv.org/abs/2611.28826, Proposition 2.1.
Authors: Nurlan Ismailov and Ualbai Umirbaev.

The algebra is written in coordinates relative to the ordered basis in the article.
The product below encodes each of its four basis products.
-/

namespace OMA.S_arxiv_2611_28826

def product {F : Type} [Field F] (u v : F × F) : F × F :=
  (2 * u.1 * v.1 + u.2 * v.2, u.2 * v.1)

def bracket {F : Type} [Field F] (u v : F × F) : F × F :=
  product u v - product v u

theorem main : ∀ (F : Type) [Field F] [CharZero F] (a b c : F × F),
    product a (bracket b c) + product b (bracket c a) + product c (bracket a b) = 0 ∧
    (3 : F) • product a (bracket a b) - (2 : F) • product (bracket a b) a -
      product b (product a a) + product a (product a b) = 0 := by
  sorry

end OMA.S_arxiv_2611_28826