import Mathlib

/-!
# Orthogonal transformations with trivial spinor norm as product of reflections $r_w$ with $(w,w)=-2$

Source: https://mathoverflow.net/questions/125549
Credit: @SirMacke

The question: for a "standard" even unimodular lattice `Λ`, i.e. a direct sum of copies of the
hyperbolic plane `U` and of `E8`, is every element of `O⁺(Λ)` (the isometries of `Λ` of spinor
norm `1`) a product of reflections `r_w(ε) = ε - 2(ε,w)/(w,w) w` with `w ∈ Λ`, `(w,w) = -2`?

Conventions (following the source):
* `Λ = U^a ⊕ E8(-1)^b` for arbitrary `a b : ℕ`, with coordinates indexed by
  `(Fin 2 × Fin a) ⊕ (Fin 8 × Fin b)`. Since the source asks for reflections in vectors of norm
  `-2`, the `E8` summands are taken negative definite (Gram matrix `-CartanMatrix.E₈`), as in the
  K3 lattice `U^3 ⊕ E8(-1)^2`; `U` has Gram matrix `!![0, 1; 1, 0]`.
* An element of `O(Λ)` is an integer matrix `g` with `gᵀ G g = G` (it is automatically
  invertible over `ℤ`, as `det G = ±1`).
* The spinor norm is defined exactly as in the source: write `g` as a product of reflections
  `r_{w_1} ⋯ r_{w_k}` (of `Λ ⊗ ℝ`, `(w_i,w_i) ≠ 0`) and multiply `sp(r_w) = 1` if `(w,w) < 0`,
  `sp(r_w) = -1` if `(w,w) > 0`. So `sp(g) = 1` iff some such factorisation has an even number
  of factors with `(w_i,w_i) > 0` (the spinor norm is well defined, so "some" = "every").
-/

namespace OMA.S_mo_125549

open Matrix

/-- Coordinates of `U^a ⊕ E8(-1)^b`. -/
abbrev Idx (a b : ℕ) := (Fin 2 × Fin a) ⊕ (Fin 8 × Fin b)

/-- Gram matrix of the hyperbolic plane `U`. -/
def U : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- Gram matrix of `U^a ⊕ E8(-1)^b`. -/
def gram (a b : ℕ) : Matrix (Idx a b) (Idx a b) ℤ :=
  Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin a => U) 0 0
    (Matrix.blockDiagonal fun _ : Fin b => -CartanMatrix.E₈)

/-- The bilinear form `(x, y) = xᵀ G y`. -/
def form {ι R : Type*} [Fintype ι] [CommRing R] (G : Matrix ι ι R) (x y : ι → R) : R :=
  x ⬝ᵥ (G *ᵥ y)

/-- The reflection `r_w(ε) = ε - 2 (ε,w)/(w,w) w`, as a matrix. -/
noncomputable def refl {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (w : ι → ℝ) : Matrix ι ι ℝ :=
  1 - (2 / form G w w) • vecMulVec w (G *ᵥ w)

/-- `g` has spinor norm `1`: it is a product of reflections in anisotropic real vectors,
an even number of which have positive norm. -/
def HasSpinorNormOne {ι : Type*} [Fintype ι] [DecidableEq ι] (G g : Matrix ι ι ℝ) : Prop :=
  ∃ l : List (ι → ℝ), (∀ w ∈ l, form G w w ≠ 0) ∧ g = (l.map (refl G)).prod ∧
    Even (l.filter fun w => 0 < form G w w).length

theorem main : ∀ (a b : ℕ) (g : Matrix (Idx a b) (Idx a b) ℤ),
    gᵀ * gram a b * g = gram a b →
    HasSpinorNormOne ((gram a b).map (Int.cast : ℤ → ℝ)) (g.map (Int.cast : ℤ → ℝ)) →
    ∃ l : List (Idx a b → ℤ), (∀ w ∈ l, form (gram a b) w w = -2) ∧
      g.map (Int.cast : ℤ → ℝ) =
        (l.map fun w => refl ((gram a b).map (Int.cast : ℤ → ℝ)) fun i => (w i : ℝ)).prod := by
  sorry

end OMA.S_mo_125549
