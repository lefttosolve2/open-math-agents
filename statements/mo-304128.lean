import Mathlib

/-!
# Tarski number is not a quasi isometric invariant, an example?

Source: https://mathoverflow.net/questions/304128 (mahdi meisami, gr.group-theory)
Credit: @zhoubobby

The question: the Tarski number `T(G)` is not a quasi-isometry invariant, that is, two groups
`G ∼_QI H` need not have `T(G) = T(H)`; give an example. The statement below is the existence
of such an example.

Conventions (as in Ershov, Golan and Sapir, "The Tarski numbers of groups", cited in the
comments on the source page):

* A group `G` has a paradoxical decomposition with `m + n` pieces if there are pairwise
  disjoint subsets `A₁, …, Aₘ, B₁, …, Bₙ` of `G` and elements `g₁, …, gₘ, h₁, …, hₙ` of `G`
  with `G = g₁A₁ ∪ ⋯ ∪ gₘAₘ = h₁B₁ ∪ ⋯ ∪ hₙBₙ`. The Tarski number `T(G)` is the least such
  `m + n`, and `T(G) = ∞` (here `⊤ : ℕ∞`) when there is none (the amenable case).
* Quasi-isometry is for finitely generated groups with word metrics: `d_S(x, y)` is the least
  length of a word in `S ∪ S⁻¹` equal to `x⁻¹ y`. A map `f : G → H` is a quasi-isometry if
  for some `K ≥ 1`, `C ≥ 0` it satisfies `d(x,y)/K - C ≤ d(f x, f y) ≤ K d(x,y) + C` and every
  point of `H` is within `C` of the image. (Being quasi-isometric does not depend on the
  finite generating sets chosen.)
-/

namespace OMA.S_mo_304128

/-- `G` has a paradoxical decomposition using `m` pieces on one side and `n` on the other. -/
def HasParadoxicalDecomposition (G : Type*) [Group G] (m n : ℕ) : Prop :=
  ∃ (A : Fin m → Set G) (B : Fin n → Set G) (g : Fin m → G) (h : Fin n → G),
    Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    (∀ i j, Disjoint (A i) (B j)) ∧
    (⋃ i, (g i * ·) '' A i) = Set.univ ∧
    (⋃ j, (h j * ·) '' B j) = Set.univ

/-- The Tarski number of `G`: the least `m + n` over its paradoxical decompositions,
`⊤` if it has none. -/
noncomputable def tarskiNumber (G : Type*) [Group G] : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m n : ℕ, HasParadoxicalDecomposition G m n ∧ k = ((m + n : ℕ) : ℕ∞)}

/-- The word length of `g` with respect to `S`: the least length of a list of elements of
`S ∪ S⁻¹` whose product is `g`. -/
noncomputable def wordLength {G : Type*} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {k : ℕ | ∃ l : List G, l.length = k ∧ (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧ l.prod = g}

/-- The word metric `d_S(x, y) = |x⁻¹ y|_S`. -/
noncomputable def wordDist {G : Type*} [Group G] (S : Finset G) (x y : G) : ℝ :=
  (wordLength S (x⁻¹ * y) : ℝ)

/-- `f` is a quasi-isometry from `(G, d_S)` to `(H, d_T)`. -/
def IsQuasiIsometry {G H : Type*} [Group G] [Group H] (S : Finset G) (T : Finset H)
    (f : G → H) : Prop :=
  ∃ K C : ℝ, 1 ≤ K ∧ 0 ≤ C ∧
    (∀ x y : G, wordDist S x y / K - C ≤ wordDist T (f x) (f y) ∧
      wordDist T (f x) (f y) ≤ K * wordDist S x y + C) ∧
    ∀ z : H, ∃ x : G, wordDist T (f x) z ≤ C

/-- There are finitely generated groups `G` and `H` that are quasi-isometric but have
different Tarski numbers. -/
theorem main :
    ∃ (G : Type) (_ : Group G) (H : Type) (_ : Group H) (S : Finset G) (T : Finset H),
      Subgroup.closure (S : Set G) = ⊤ ∧ Subgroup.closure (T : Set H) = ⊤ ∧
      (∃ f : G → H, IsQuasiIsometry S T f) ∧
      tarskiNumber G ≠ tarskiNumber H := by
  sorry

end OMA.S_mo_304128
