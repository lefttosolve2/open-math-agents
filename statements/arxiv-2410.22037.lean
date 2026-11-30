import Mathlib

/-!
# Rational involution of the Hermitian quotient model

Barbara Gatti and Gioia Schulte, *On a Galois cover of the Hermitian curve of genus
𝔤 = (q − 1)²/8*, the substitution and involution identities in the proof of Lemma 4.
https://arxiv.org/abs/2410.22037

On the chart where both coordinates are nonzero, the rational map Θ sends the
defining equation (2) to a monomial multiple of itself. Its second iterate
recovers the original coordinates. The identities hold over the base field
and over any extension.
-/

namespace OMA.S_arxiv_2410_22037

def curve {F : Type*} [Field F] (q : ℕ) (x y : F) : F :=
  y ^ q + y * x ^ ((q - 1) / 2) - x ^ (q - (q - 1) / 4)

def theta {F : Type*} [Field F] (x y : F) : F × F :=
  (x ^ 3 / y ^ 4, x ^ 2 / y ^ 3)

theorem main : ∀ {F : Type*} [Field F] (q : ℕ) (_hq : q % 4 = 1)
    (x y : F) (_hx : x ≠ 0) (_hy : y ≠ 0),
    let z := theta x y
    y ^ (3 * q + 1) / x ^ ((3 * q + 1) / 2) * curve q z.1 z.2 = curve q x y ∧
      theta z.1 z.2 = (x, y) := by
  sorry

end OMA.S_arxiv_2410_22037
