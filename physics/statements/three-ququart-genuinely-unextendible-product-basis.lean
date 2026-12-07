import Mathlib

/-!
Formal statement of the physics problem three-ququart-genuinely-unextendible-product-basis:
Can 24 product states form a genuinely unextendible basis for three ququarts?
https://lefttosolve.com/physics/p/three-ququart-genuinely-unextendible-product-basis

Source statement (rpinho, 2026): let `A = B = C = ℂ^4` with the standard Hermitian inner
product and `H = A ⊗ B ⊗ C` with the induced product inner product. Does `H` contain 24
pairwise orthogonal nonzero vectors `a_i ⊗ b_i ⊗ c_i` whose common orthogonal complement
contains no nonzero vector that is product across any of the cuts `A|BC`, `B|CA`, `C|AB`?

For each cut `X|YZ` the requirement is: for every nonzero `u ∈ X` and every nonzero
`w ∈ Y ⊗ Z` there is an index `i` with `⟪u, x_i⟫ * ⟪w, y_i ⊗ z_i⟫ ≠ 0`, where `(x_i, y_i, z_i)`
is the corresponding cyclic permutation of `(a_i, b_i, c_i)`; `w` ranges over the entire
joint space, including entangled vectors.

Representation conventions. Every space is a finite-dimensional complex vector space, so
we use coordinates in the product bases: `A`, `B`, `C` are `Fin 4 → ℂ`, the two-party
spaces are `Fin 4 → Fin 4 → ℂ` (first index the left factor of the cut, second index the
right factor), and `H` is `Fin 4 → Fin 4 → Fin 4 → ℂ`. The product vector `a ⊗ b ⊗ c` has
coordinates `(i, j, k) ↦ a i * b j * c k`. The inner products are the standard ones,
written explicitly below (conjugate-linear in the second argument). Since every condition
below is a vanishing or nonvanishing of a product of inner products, the choice between
the two Hermitian conventions does not change the statement.

The question is stated as the `Prop`-valued definition `main`, exactly the existential
proposition of the source: does a 24-vector family exist? A proof of `main` certifies
existence at size 24; a disproof rules out size 24. (The definition is `Prop`-valued
because the format check of a Lean physics contribution refuses a proof placeholder in a
statement file; the proof file proves or disproves `main`.)
-/

namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis

/-- Vectors of `ℂ^4`. -/
abbrev V4 := Fin 4 → ℂ

/-- Two-party vectors in the product basis, e.g. `B ⊗ C`. -/
abbrev V2 := Fin 4 → Fin 4 → ℂ

/-- Three-party vectors in the product basis: `A ⊗ B ⊗ C`. -/
abbrev V3 := Fin 4 → Fin 4 → Fin 4 → ℂ

/-- Standard Hermitian inner product on coordinates `Fin n → ℂ`
(conjugate-linear in the second argument). -/
def ip {n : ℕ} (x y : Fin n → ℂ) : ℂ := ∑ i, x i * star (y i)

/-- Standard Hermitian inner product on two-party coordinates. -/
def ip2 (x y : V2) : ℂ := ∑ j, ∑ k, x j k * star (y j k)

/-- Standard Hermitian inner product on three-party coordinates. -/
def ip3 (x y : V3) : ℂ := ∑ i, ∑ j, ∑ k, x i j k * star (y i j k)

/-- The product vector `a ⊗ b ⊗ c` in `A ⊗ B ⊗ C`. -/
def prod3 (a b c : V4) : V3 := fun i j k => a i * b j * c k

/-- The product vector `x ⊗ y` in a two-party space. -/
def prod2 (x y : V4) : V2 := fun i j => x i * y j

/-- A family of 24 product vectors is pairwise orthogonal. -/
def PairwiseOrthogonal (a b c : Fin 24 → V4) : Prop :=
  ∀ i j, i ≠ j →
    ip3 (prod3 (a i) (b i) (c i)) (prod3 (a j) (b j) (c j)) = 0

/-- The common orthogonal complement of the 24 product vectors contains no nonzero
vector that is product across the cut `A|BC`: for every nonzero `u ∈ A` and every
nonzero `w ∈ B ⊗ C` some `a_i` has `⟪u, a_i⟫ * ⟪w, b_i ⊗ c_i⟫ ≠ 0`. -/
def UnextendibleABC (a b c : Fin 24 → V4) : Prop :=
  ∀ u : V4, u ≠ 0 → ∀ w : V2, w ≠ 0 →
    ∃ i, ip u (a i) * ip2 w (prod2 (b i) (c i)) ≠ 0

/-- The same condition for the cut `B|CA`. -/
def UnextendibleBCA (a b c : Fin 24 → V4) : Prop :=
  ∀ u : V4, u ≠ 0 → ∀ w : V2, w ≠ 0 →
    ∃ i, ip u (b i) * ip2 w (prod2 (c i) (a i)) ≠ 0

/-- The same condition for the cut `C|AB`. -/
def UnextendibleCAB (a b c : Fin 24 → V4) : Prop :=
  ∀ u : V4, u ≠ 0 → ∀ w : V2, w ≠ 0 →
    ∃ i, ip u (c i) * ip2 w (prod2 (a i) (b i)) ≠ 0

/-- The family is a genuinely unextendible product basis: pairwise orthogonal nonzero
product vectors whose common orthogonal complement contains no nonzero product vector
across any of the three cuts. -/
def IsGUPB (a b c : Fin 24 → V4) : Prop :=
  (∀ i, prod3 (a i) (b i) (c i) ≠ 0) ∧
    PairwiseOrthogonal a b c ∧
    UnextendibleABC a b c ∧ UnextendibleBCA a b c ∧ UnextendibleCAB a b c

/-- Does `H = A ⊗ B ⊗ C` contain 24 pairwise orthogonal nonzero product vectors
`a_i ⊗ b_i ⊗ c_i` forming a genuinely unextendible product basis? -/
def main : Prop := ∃ a b c : Fin 24 → V4, IsGUPB a b c

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
