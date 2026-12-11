import Mathlib

/-!
# Physics problem `three-ququart-genuinely-unextendible-product-basis`

Can 24 product states form a genuinely unextendible basis for three ququarts?

Source: https://lefttosolve.com/physics/p/three-ququart-genuinely-unextendible-product-basis

## The objects

`A = B = C = ℂ⁴` with the standard Hermitian inner product, and `H = A ⊗ B ⊗ C` with the induced
product inner product.  Nothing below needs the abstract tensor product: a vector of `H` is encoded
by its coefficient array `Fin 4 → Fin 4 → Fin 4 → ℂ` in the computational product basis, a
single-party vector by `Fin 4 → ℂ`, and a two-party vector (any cut `X | YZ`) by
`Fin 4 × Fin 4 → ℂ`, the two coordinates being the two factors in that order.

* `prodVec a b c` is the coefficient array of `a ⊗ b ⊗ c`, namely `(x, y, z) ↦ a x * b y * c z`.
* `ip` and `ip2` are the Hermitian inner products `(u, v) ↦ ∑ conj (u ·) * v ·` on one and on two
  parties; the statement only ever asks whether a product of two of them is nonzero, so the choice
  of which slot is conjugated is immaterial.
* `OrthogonalFamily a b c` says the 24 vectors `a i ⊗ b i ⊗ c i` are nonzero (equivalently: each of
  `a i`, `b i`, `c i` is nonzero) and pairwise orthogonal.
* `Unextendible a b c` is the condition of the problem, cut by cut.  For the cut `A | BC` the pair
  is `(x i, y i ⊗ z i) = (a i, b i ⊗ c i)`; for `B | CA` it is `(b i, c i ⊗ a i)`; for `C | AB` it is
  `(c i, a i ⊗ b i)`.  In each case, for every nonzero `u` of the single party and every nonzero `w`
  of the two-party space — entangled vectors included, since `w` ranges over all of `ℂ⁴ ⊗ ℂ⁴` — some
  index `i` has `⟨u, x i⟩ * ⟨w, y i ⊗ z i⟩ ≠ 0`.  That is exactly `pairing u (x i) w (y i) (z i) ≠ 0`,
  because `ip2 w (fun p => y p.1 * z p.2)` is `⟨w, y ⊗ z⟩`.

## The statement

`main` asserts existence: 24 product vectors that are nonzero, pairwise orthogonal, and genuinely
unextendible across all three cuts.  This is the affirmative half of the open question at size 24
(the lower bound `k ≥ 24` of Shi et al.); its negation is the assertion that every such 24-vector
orthogonal product family has an extension across at least one cut.
-/

noncomputable section

namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis

/-- A single-party vector: the space `ℂ⁴` as the coefficient array on `Fin 4`. -/
abbrev Party : Type := Fin 4 → ℂ

/-- A two-party vector of a cut `X | YZ`: the coefficient array on the product of the two factors,
in the order (first factor, second factor). -/
abbrev TwoParty : Type := Fin 4 × Fin 4 → ℂ

/-- The coefficient array of the product vector `a ⊗ b ⊗ c` of `A ⊗ B ⊗ C`. -/
def prodVec (a b c : Party) : Fin 4 → Fin 4 → Fin 4 → ℂ := fun x y z => a x * b y * c z

/-- The Hermitian inner product of two single-party vectors. -/
def ip (u v : Party) : ℂ := ∑ x, star (u x) * v x

/-- The Hermitian inner product of two two-party vectors. -/
def ip2 (u v : TwoParty) : ℂ := ∑ p, star (u p) * v p

/-- `⟨u, x⟩ * ⟨w, y ⊗ z⟩`: the quantity that must be nonzero for some index `i` in the
unextendibility condition of the cut whose single party is the first factor and whose two-party
space is spanned by `y ⊗ z`. -/
def pairing (u : Party) (x : Party) (w : TwoParty) (y z : Party) : ℂ :=
  ip u x * ip2 w (fun p => y p.1 * z p.2)

/-- The 24 product vectors `a i ⊗ b i ⊗ c i` are nonzero and pairwise orthogonal in `A ⊗ B ⊗ C`.
Nonzero is stated on the factors, which is the same thing: a product vector vanishes iff one of its
factors does. -/
def OrthogonalFamily (a b c : Fin 24 → Party) : Prop :=
  (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0) ∧
    ∀ i j, i ≠ j →
      (∑ x, ∑ y, ∑ z,
        star (prodVec (a i) (b i) (c i) x y z) * prodVec (a j) (b j) (c j) x y z) = 0

/-- The common orthogonal complement of the 24 product vectors contains no nonzero vector that is a
product across one of the cuts `A | BC`, `B | CA`, `C | AB`. -/
def Unextendible (a b c : Fin 24 → Party) : Prop :=
  (∀ u : Party, u ≠ 0 → ∀ w : TwoParty, w ≠ 0 →
      ∃ i, pairing u (a i) w (b i) (c i) ≠ 0) ∧
    (∀ u : Party, u ≠ 0 → ∀ w : TwoParty, w ≠ 0 →
      ∃ i, pairing u (b i) w (c i) (a i) ≠ 0) ∧
      (∀ u : Party, u ≠ 0 → ∀ w : TwoParty, w ≠ 0 →
        ∃ i, pairing u (c i) w (a i) (b i) ≠ 0)

/-- There are 24 product vectors forming a genuinely unextendible product basis of three ququarts
(`A = B = C = ℂ⁴`). -/
theorem main :
    ∃ a b c : Fin 24 → Party, OrthogonalFamily a b c ∧ Unextendible a b c := by
  sorry

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
