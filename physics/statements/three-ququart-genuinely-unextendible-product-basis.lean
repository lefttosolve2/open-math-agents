import Mathlib

/-!
Formal statement of the physics problem three-ququart-genuinely-unextendible-product-basis: Does C^4 ⊗ C^4 ⊗ C^4 contain 24 pairwise orthogonal product vectors whose common orthogonal complement contains no nonzero vector product across any of the cuts A|BC, B|CA, C|AB?
https://lefttosolve.com/physics/p/three-ququart-genuinely-unextendible-product-basis
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* `A = B = C = Fin 4 → ℂ` with the standard Hermitian inner product; the joint space is
  `Ket := Fin 4 → Fin 4 → Fin 4 → ℂ` (the tensor `a ⊗ b ⊗ c` is
  `fun i j k => a i * b j * c k`).
* `inner x y = ∑ i j k, conj (x i j k) * y i j k`.
* A product vector across the cut `A | BC` is `fun i j k => a i * w (j, k)` with
  `a : Fin 4 → ℂ` and `w : Fin 4 × Fin 4 → ℂ`; similarly for the other cuts.
* `GenuinelyUnextendible vecs`: the `24` vectors are pairwise orthogonal, nonzero and product
  (`∃ a b c, vec i = a ⊗ b ⊗ c`), and for each cut and each nonzero `u` in the single-system
  space and nonzero `w` in the other factor, some index `i` has
  `⟨u, x_i⟩ * ⟨w, y_i ⊗ z_i⟩ ≠ 0` (the inner products are the standard ones on the factor).
* The target: an existence proof for 24 vectors, or a proof that every such family has an
  extension across at least one cut.
-/

namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis

open scoped BigOperators

/-- The three-ququart Hilbert space. -/
abbrev Ket := Fin 4 → Fin 4 → Fin 4 → ℂ

/-- The product vector `a ⊗ b ⊗ c`. -/
def prod (a b c : Fin 4 → ℂ) : Ket := fun i j k => a i * b j * c k

/-- The Hilbert-space inner product (linear in the second argument). -/
noncomputable def inner (x y : Ket) : ℂ := ∑ i, ∑ j, ∑ k, starRingEnd ℂ (x i j k) * y i j k

/-- Pairwise orthogonal, nonzero product vectors. -/
def OrthogonalProductFamily (vec : Fin 24 → Ket) : Prop :=
  (∀ i, vec i ≠ 0) ∧
  (∀ i, ∃ a b c : Fin 4 → ℂ, vec i = prod a b c) ∧
  (∀ i j, i ≠ j → inner (vec i) (vec j) = 0)

/-- The cut condition for the family: for every nonzero `u` in one system and nonzero `w` in
the tensor of the other two, some vector has nonzero inner product with `u ⊗ w`. -/
def CutUnextendible (vec : Fin 24 → Ket) : Prop :=
  (∀ (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ), u ≠ 0 → w ≠ 0 →
    ∃ i, ∃ a b c : Fin 4 → ℂ, vec i = prod a b c ∧
      (∑ x, starRingEnd ℂ (u x) * a x) *
        (∑ p : Fin 4 × Fin 4, starRingEnd ℂ (w p) * (b p.1 * c p.2)) ≠ 0) ∧
  (∀ (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ), u ≠ 0 → w ≠ 0 →
    ∃ i, ∃ a b c : Fin 4 → ℂ, vec i = prod a b c ∧
      (∑ x, starRingEnd ℂ (u x) * b x) *
        (∑ p : Fin 4 × Fin 4, starRingEnd ℂ (w p) * (a p.1 * c p.2)) ≠ 0) ∧
  (∀ (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ), u ≠ 0 → w ≠ 0 →
    ∃ i, ∃ a b c : Fin 4 → ℂ, vec i = prod a b c ∧
      (∑ x, starRingEnd ℂ (u x) * c x) *
        (∑ p : Fin 4 × Fin 4, starRingEnd ℂ (w p) * (a p.1 * b p.2)) ≠ 0)

/-- Genuinely unextendible product basis: pairwise orthogonal product vectors whose common
orthogonal complement has no nonzero product vector across any cut. -/
def GenuinelyUnextendible (vec : Fin 24 → Ket) : Prop :=
  OrthogonalProductFamily vec ∧ CutUnextendible vec

/-- The target: existence of 24 such vectors, or every such 24-family has an extension
across at least one cut. -/
theorem main : (∃ vec : Fin 24 → Ket, GenuinelyUnextendible vec) ∨
    ¬ (∃ vec : Fin 24 → Ket, GenuinelyUnextendible vec) := by
  sorry

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
