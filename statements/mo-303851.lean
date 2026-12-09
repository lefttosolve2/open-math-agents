import Mathlib

/-!
# Are the Alexander-Whitney and Eilenberg-Zilber maps homotopy inverse in arbitrary abelian categories?

Source: https://mathoverflow.net/questions/303851
Credit: @nlhoahiep

Question, as the source states it: "Let A be a monoidal abelian category. Let A and B be
simplicial objects in A, and let N_*(-) denote the normalized chain complex functor. Let
AW_{A,B} : N_*(A ⊗ B) ⟶ N_*(A) ⊗ N_*(B) and EZ_{A,B} : N_*(A) ⊗ N_*(B) ⟶ N_*(A ⊗ B) denote
the Alexander-Whitney map and the Eilenberg-Zilber map respectively. ... Is it true that
EZ_{A,B} ∘ AW_{A,B} ~ Id_{N_*(A ⊗ B)} for an arbitrary monoidal abelian category A?"

Conventions:
* A monoidal abelian category is an abelian category (`[Category.{v} C] [Abelian C]`)
  equipped with a biadditive monoidal structure (`[MonoidalCategory C]
  [MonoidalPreadditive C]`), quantified over arbitrary universes `u, v`, with no additional
  exactness, braiding, or closedness hypotheses.
* Simplicial objects are `SimplicialObject C`, equipped with Mathlib's pointwise monoidal
  structure `A ⊗ B` (`(A ⊗ B) _⦋n⦌ = A _⦋n⦌ ⊗ B _⦋n⦌`).
* The normalized chain complex functor `N_*(-)` is Mathlib's `normalizedMooreComplex C :
  SimplicialObject C ⥤ ChainComplex C ℕ` (intersection of kernels of `δ 1, ..., δ n`, with
  differential induced by `δ 0`), together with its canonical inclusion
  `inclusionOfMooreComplexMap` into the alternating face map complex and Dold-Kan retraction
  `PInftyToNormalizedMooreComplex` (which identifies it with the quotient by degeneracies).
* In degree `n`, `(N_*(A) ⊗ N_*(B))_n` is the finite biproduct
  `⨁ (p : Fin (n + 1)), N_p(A) ⊗ N_{n - p}(B)` (`normalizedTensorObj`).
* `alexanderWhitney` and `eilenbergZilber` define `AW_{A,B}` and `EZ_{A,B}` degreewise via
  the standard front/back face maps (`SimplexCategory.subinterval`) and signed
  `(p, n - p)`-shuffle degeneracies (`Equiv.Perm.sign`), composed with
  `inclusionOfMooreComplexMap` and `PInftyToNormalizedMooreComplex`. In Lean's diagrammatic
  order, `EZ_{A,B} ∘ AW_{A,B}` is `alexanderWhitney A B n ≫ eilenbergZilber A B n`.
* Chain homotopy `~` on `N := (normalizedMooreComplex C).obj (A ⊗ B)` is stated directly as
  the existence of degree-raising maps `h : ∀ n : ℕ, N.X n ⟶ N.X (n + 1)` satisfying
  `AW_0 ≫ EZ_0 - 𝟙 = h 0 ≫ N.d 1 0` and
  `AW_{n+1} ≫ EZ_{n+1} - 𝟙 = N.d (n + 1) n ≫ h n + h (n + 1) ≫ N.d (n + 2) (n + 1)`,
  which is equivalent to Mathlib's `Nonempty (Homotopy _ (𝟙 N))` for `ChainComplex C ℕ`
  without requiring the chain-map identities for `AW` and `EZ` to be proved inside the
  statement file.

`main` states the positive answer.
-/

namespace OMA.S_mo_303851

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  AlgebraicTopology AlgebraicTopology.DoldKan Opposite
open scoped Simplicial

/-- The front `p`-face `⦋p⦌ ⟶ ⦋n⦌` sending `i ↦ i`. -/
def frontFace (n p : ℕ) (hp : p ≤ n) : ⦋p⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.subinterval 0 p (by omega)

/-- The back `(n - p)`-face `⦋n - p⦌ ⟶ ⦋n⦌` sending `j ↦ p + j`. -/
def backFace (n p : ℕ) (hp : p ≤ n) : ⦋n - p⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.subinterval p (n - p) (by omega)

/-- A `(p, n - p)`-shuffle: a permutation `σ` of `Fin n` that is order-preserving on
`{i | i.val < p}` and on `{i | p ≤ i.val}`. -/
def IsShuffle (n p : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i j : Fin n, i < j → j.val < p → σ i < σ j) ∧
  (∀ i j : Fin n, i < j → p ≤ i.val → σ i < σ j)

instance (n p : ℕ) (σ : Equiv.Perm (Fin n)) : Decidable (IsShuffle n p σ) :=
  inferInstanceAs (Decidable
    ((∀ i j : Fin n, i < j → j.val < p → σ i < σ j) ∧
     (∀ i j : Fin n, i < j → p ≤ i.val → σ i < σ j)))

/-- The left degeneracy map `⦋n⦌ ⟶ ⦋p⦌` associated to a `(p, n - p)`-shuffle `σ`,
counting how many indices `< k` land in `{0, ..., p - 1}` under `σ⁻¹`. -/
def shuffleLeft (n p : ℕ) (σ : Equiv.Perm (Fin n)) : ⦋n⦌ ⟶ ⦋p⦌ :=
  SimplexCategory.mkHom
    { toFun := fun k =>
        ⟨(Finset.univ.filter fun i : Fin n => i.val < k.val ∧ (σ.symm i).val < p).card,
         Nat.lt_succ_of_le <|
           (Finset.card_le_card_of_injOn (t := Finset.range p) (fun i => (σ.symm i).val)
             (fun i hi => by
               simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                 Finset.mem_range] at hi ⊢
               exact hi.2)
             (fun i _ j _ hij => σ.symm.injective (Fin.ext hij))).trans_eq
             (Finset.card_range p)⟩
      monotone' := fun k₁ k₂ hk =>
        Fin.mk_le_mk.mpr <| Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨lt_of_lt_of_le hi.1 (Fin.le_iff_val_le_val.mp hk), hi.2⟩ }

/-- The right degeneracy map `⦋n⦌ ⟶ ⦋n - p⦌` associated to a `(p, n - p)`-shuffle `σ`,
counting how many indices `< k` land in `{p, ..., n - 1}` under `σ⁻¹`. -/
def shuffleRight (n p : ℕ) (σ : Equiv.Perm (Fin n)) : ⦋n⦌ ⟶ ⦋n - p⦌ :=
  SimplexCategory.mkHom
    { toFun := fun k =>
        ⟨(Finset.univ.filter fun i : Fin n => i.val < k.val ∧ p ≤ (σ.symm i).val).card,
         Nat.lt_succ_of_le <|
           (Finset.card_le_card_of_injOn (t := Finset.range (n - p))
             (fun i => (σ.symm i).val - p)
             (fun i hi => by
               simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                 Finset.mem_range] at hi ⊢
               have := (σ.symm i).isLt
               omega)
             (fun i hi j hj hij => by
               simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hij
               exact σ.symm.injective (Fin.ext (by omega)))).trans_eq
             (Finset.card_range (n - p))⟩
      monotone' := fun k₁ k₂ hk =>
        Fin.mk_le_mk.mpr <| Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨lt_of_lt_of_le hi.1 (Fin.le_iff_val_le_val.mp hk), hi.2⟩ }

section

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- The degree-`n` object `⨁_{p=0}^n N_p(A) ⊗ N_{n - p}(B)` of `N_*(A) ⊗ N_*(B)`. -/
noncomputable def normalizedTensorObj (A B : SimplicialObject C) (n : ℕ) : C :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  ⨁ fun p : Fin (n + 1) =>
    ((normalizedMooreComplex C).obj A).X p.1 ⊗
    ((normalizedMooreComplex C).obj B).X (n - p.1)

/-- The degree-`n` Alexander-Whitney map `AW_{A,B} : N_n(A ⊗ B) ⟶ (N_*(A) ⊗ N_*(B))_n`. -/
noncomputable def alexanderWhitney (A B : SimplicialObject C) (n : ℕ) :
    ((normalizedMooreComplex C).obj (A ⊗ B)).X n ⟶ normalizedTensorObj A B n :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  biproduct.lift fun p : Fin (n + 1) =>
    (inclusionOfMooreComplexMap (A ⊗ B)).f n ≫
      (A.map (frontFace n p.1 (Nat.lt_succ_iff.mp p.2)).op ⊗ₘ
        B.map (backFace n p.1 (Nat.lt_succ_iff.mp p.2)).op) ≫
      ((PInftyToNormalizedMooreComplex A).f p.1 ⊗ₘ
        (PInftyToNormalizedMooreComplex B).f (n - p.1))

/-- The degree-`n` Eilenberg-Zilber (shuffle) map
`EZ_{A,B} : (N_*(A) ⊗ N_*(B))_n ⟶ N_n(A ⊗ B)`. -/
noncomputable def eilenbergZilber (A B : SimplicialObject C) (n : ℕ) :
    normalizedTensorObj A B n ⟶ ((normalizedMooreComplex C).obj (A ⊗ B)).X n :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  biproduct.desc fun p : Fin (n + 1) =>
    ((inclusionOfMooreComplexMap A).f p.1 ⊗ₘ
      (inclusionOfMooreComplexMap B).f (n - p.1)) ≫
      (∑ σ ∈ Finset.univ.filter (IsShuffle n p.1),
        (Equiv.Perm.sign σ : ℤ) •
          (A.map (shuffleLeft n p.1 σ).op ⊗ₘ B.map (shuffleRight n p.1 σ).op)) ≫
      (PInftyToNormalizedMooreComplex (A ⊗ B)).f n

end

theorem main :
    ∀ (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
      (A B : SimplicialObject C),
      let N := (normalizedMooreComplex C).obj (A ⊗ B)
      ∃ h : ∀ n : ℕ, N.X n ⟶ N.X (n + 1),
        alexanderWhitney A B 0 ≫ eilenbergZilber A B 0 - 𝟙 (N.X 0) = h 0 ≫ N.d 1 0 ∧
        ∀ n : ℕ,
          alexanderWhitney A B (n + 1) ≫ eilenbergZilber A B (n + 1) - 𝟙 (N.X (n + 1)) =
            N.d (n + 1) n ≫ h n + h (n + 1) ≫ N.d (n + 2) (n + 1) := by
  sorry

end OMA.S_mo_303851
