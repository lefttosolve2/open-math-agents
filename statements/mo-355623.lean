import Mathlib

/-!
# Norms of Siegel's lattices c_k and c_∞ (MathOverflow 355623)

Source: https://mathoverflow.net/questions/355623
-- Credit: @max-otc

Setting: `K = ℚ(√-p)` with `d_K = -p`, `p = 4k+3` prime and `h_K = 1`. Let `f = 4m+1` be a
prime inert in `K`, `𝒪 = ℤ + f𝒪_K` the order of conductor `f`, and `ω = (f p + √-p)/2`.
Siegel's lattices are `c_j = [f, j - ω]` for `-(f-1)/2 ≤ j ≤ (f-1)/2` and `c_∞ = [1, -f ω]`,
where `𝒪 = [1, -f ω]`.

The claim in the question (the asker's computation): `N(c_j) = N(c_∞) = 1`, where
`N(c) = N(f c) / f^2` and `N(f c) = (𝒪 : f c) = |det|` of the change of basis from `𝒪`
to `f c`. The answers and comments dispute this (the norm should be `f`).

Conventions: an element `a + b√-p` of `K` is the pair `(a, b) : ℚ × ℚ`. The index
`(𝒪 : L)` of a lattice `L = [u, v]` is `|det(u, v)| / |det(𝒪)|`. The condition `h_K = 1`
for a prime `p ≡ 3 (mod 4)` is equivalent to `p ∈ {3, 7, 11, 19, 43, 67, 163}`
(Baker–Heegner–Stark). `f` is inert in `K` iff `-p` is a non-square modulo `f`.
-/

namespace OMA.S_mo_355623

/-- Determinant of two vectors in the basis `(1, √-p)`. -/
def det2 (u v : ℚ × ℚ) : ℚ := u.1 * v.2 - u.2 * v.1

/-- Scalar multiplication by a rational number. -/
def smul' (c : ℚ) (u : ℚ × ℚ) : ℚ × ℚ := (c * u.1, c * u.2)

/-- `ω = (f p + √-p) / 2`. -/
def omega (p f : ℕ) : ℚ × ℚ := ((f : ℚ) * p / 2, 1 / 2)

/-- Basis of the order `𝒪 = [1, -f ω]`. -/
def orderBasis (p f : ℕ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  ((1, 0), smul' (-(f : ℚ)) (omega p f))

/-- Norm of the lattice `[u, v]`: `N(c) = N(f c) / f^2`, with
`N(f c) = (𝒪 : f c) = |det(f u, f v)| / |det 𝒪|`. -/
def latticeNorm (p f : ℕ) (u v : ℚ × ℚ) : ℚ :=
  (|det2 (smul' (f : ℚ) u) (smul' (f : ℚ) v)| /
      |det2 (orderBasis p f).1 (orderBasis p f).2|) / (f : ℚ) ^ 2

/-- The lattice `c_j = [f, j - ω]`. -/
def normCk (p f : ℕ) (j : ℤ) : ℚ :=
  latticeNorm p f ((f : ℚ), 0)
    ((j : ℚ) - (omega p f).1, -(omega p f).2)

/-- The lattice `c_∞ = [1, -f ω]`. -/
def normCinf (p f : ℕ) : ℚ :=
  latticeNorm p f (1, 0) (smul' (-(f : ℚ)) (omega p f))

theorem main :
    ∀ p f m : ℕ, p.Prime → (∃ k : ℕ, p = 4 * k + 3) →
      p ∈ ({3, 7, 11, 19, 43, 67, 163} : Finset ℕ) →
      f.Prime → f = 4 * m + 1 →
      ¬ IsSquare (((-(p : ℤ) : ℤ) : ZMod f)) →
      (∀ j : ℤ, -((f : ℤ) - 1) ≤ 2 * j → 2 * j ≤ (f : ℤ) - 1 →
        normCk p f j = 1) ∧ normCinf p f = 1 := by
  sorry

end OMA.S_mo_355623
