import Mathlib

/-!
Formal statement of the physics problem three-ququart-genuinely-unextendible-product-basis:
On 4 ⊗ 4 ⊗ 4, is there a genuinely unextendible product basis of 24 vectors?
https://lefttosolve.com/physics/p/three-ququart-genuinely-unextendible-product-basis

## Encoding

Each local space `A`, `B`, `C` is `ℂ^4`, modelled as `EuclideanSpace ℂ (Fin 4)` with Mathlib's inner product. A
*joint* space such as `B ⊗ C` is modelled by the index type `Fin 4 × Fin 4`, with a product vector represented by
`tensorVec b c : EuclideanSpace ℂ (Fin 4 × Fin 4)`, `(b ⊗ c) (j,k) = b j * c k`. This is faithful for the purposes of
this statement because every quantity that occurs is an inner product, and
`⟪a' ⊗ b' ⊗ c', a ⊗ b ⊗ c⟫ = ⟪a',a⟫ * ⟪b',b⟫ * ⟪c',c⟫`, which is `prodInner` below.

`prodInner a b c a' b' c'` is the inner product of two triple product vectors. Two product vectors are *orthogonal*
exactly when it vanishes (`OrthPair`).

For a cut `X | YZ`, a family `f` of product vectors is **extended** at that cut when there exists a vector `w` of the
joint space, orthogonal to every `y_i ⊗ z_i`, with `w ≠ 0` — i.e. some nonzero vector in the common orthogonal
complement is itself a product across that cut. `GenuinelyUnextendible f` says no cut admits such a `w`, which is the
negation of extendibility at each of the three cuts.

The target is an existence proof for 24 such vectors, or a proof that every 24-vector orthogonal product family has an
extension across at least one cut. The statement below is the **existence** claim; its negation is the negative
answer.

Written by @thread3d.
-/

namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis

open scoped ComplexConjugate

/-- A local qutrit-ququart space: `ℂ^4`. -/
abbrev Q : Type := Fin 4 → ℂ

/-- The tensor product `B ⊗ C` of the second and third local spaces. -/
abbrev Q2 : Type := Fin 4 × Fin 4 → ℂ

noncomputable section

/-- The standard Hermitian inner product on `ℂ^4`, defined explicitly as `∑ j, conj (u j) * v j`. -/
def ip (u v : Q) : ℂ := ∑ j : Fin 4, conj (u j) * v j

/-- The standard Hermitian inner product on the joint space `B ⊗ C`. -/
def ip2 (u v : Q2) : ℂ := ∑ p : Fin 4 × Fin 4, conj (u p) * v p

/-- The product vector `b ⊗ c` in the joint space `B ⊗ C`. -/
def tensorVec (b c : Q) : Q2 := fun p : Fin 4 × Fin 4 => b p.1 * c p.2

/-- Inner product of the product vectors `a ⊗ b ⊗ c` and `a' ⊗ b' ⊗ c'` on `A ⊗ B ⊗ C`. -/
def prodInner (a b c a' b' c' : Q) : ℂ :=
  ip a a' * ip b b' * ip c c'

/-- Two product vectors are orthogonal exactly when their inner product vanishes. -/
def OrthPair (p q : Q × Q × Q) : Prop :=
  prodInner p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 = 0

/-- A family of product vectors, pairwise orthogonal and all nonzero. -/
def IsOrthogonalProductFamily (f : Fin 24 → Q × Q × Q) : Prop :=
  (∀ i, f i ≠ (0, 0, 0)) ∧ ∀ i j, i ≠ j → OrthPair (f i) (f j)

/-- The family is **extendible at the cut** `A | BC`: there is a nonzero vector `u` in `A` orthogonal to every
first tensor factor. -/
def ExtendibleAtA (f : Fin 24 → Q × Q × Q) : Prop :=
  ∃ u : Q, u ≠ 0 ∧ ∀ i, ip u (f i).1 = 0

/-- The family is **extendible at the cut** `B | CA`: there is a nonzero vector `u` in `B` orthogonal to every
second tensor factor. -/
def ExtendibleAtB (f : Fin 24 → Q × Q × Q) : Prop :=
  ∃ u : Q, u ≠ 0 ∧ ∀ i, ip u (f i).2.1 = 0

/-- The family is **extendible at the cut** `C | AB`: there is a nonzero vector `u` in `C` orthogonal to every
third tensor factor. -/
def ExtendibleAtC (f : Fin 24 → Q × Q × Q) : Prop :=
  ∃ u : Q, u ≠ 0 ∧ ∀ i, ip u (f i).2.2 = 0

/-- The family is **genuinely unextendible**: no cut admits a nonzero product vector in the common orthogonal
complement. -/
def GenuinelyUnextendible (f : Fin 24 → Q × Q × Q) : Prop :=
  ¬ ExtendibleAtA f ∧ ¬ ExtendibleAtB f ∧ ¬ ExtendibleAtC f

/-- **Three-ququart genuinely unextendible product basis.** There exist 24 pairwise orthogonal nonzero product
vectors in `ℂ^4 ⊗ ℂ^4 ⊗ ℂ^4` whose common orthogonal complement contains no nonzero product vector across any of the
three cuts. -/
theorem main : ∃ f : Fin 24 → Q × Q × Q, IsOrthogonalProductFamily f ∧ GenuinelyUnextendible f := by
  sorry

end

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
