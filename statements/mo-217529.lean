import Mathlib

/-!
# A question of braid words

Source: https://mathoverflow.net/questions/217529
Credit: @SirMacke

Let `(W, S)` be a Coxeter system with `S = {s₁, …, sₙ}` and let `B(W, S)` be the corresponding
Artin–Tits (braid) group, with standard generators `σ₁, …, σₙ`. Question: if `β ∈ B(W, S)` has two
reduced braid words (words of minimal length over `{σᵢ} ∪ {σᵢ⁻¹}`) of the form
`σ_{i₁}^{ε₁} ⋯ σ_{i_k}^{ε_k}` and `σ_{i₁}^{δ₁} ⋯ σ_{i_k}^{δ_k}` (same sequence of indices,
`εⱼ, δⱼ ∈ {±1}`), must `εⱼ = δⱼ` for all `j`?

Conventions.
* The Coxeter system is given by a Coxeter matrix `M : CoxeterMatrix (Fin n)` (Mathlib), where the
  entry `0` encodes `m = ∞`.
* The Artin–Tits group of `M` is the group presented by generators `σᵢ` and, for each pair `i, j`,
  the braid relation `σᵢ σⱼ σᵢ ⋯ = σⱼ σᵢ σⱼ ⋯` (both sides alternating products of length `M i j`).
  For `M i j = 0` (i.e. `∞`) both sides are empty and there is no relation; for `i = j` the relation
  is trivial.
* A braid word is a list of letters `(i, ε)` with `i : Fin n` and `ε : ℤˣ` (i.e. `ε = ±1`), standing
  for `σᵢ ^ ε`. It is reduced if no word of strictly smaller length represents the same element.
* "Two reduced words with the same index sequence" is expressed as: two reduced words `w, w'` with the
  same value and `w.map Prod.fst = w'.map Prod.fst`; the conclusion `w = w'` says all signs agree.
-/

namespace OMA.S_mo_217529

/-- The product in the free group of the alternating word `… i i'` of length `m` (ending with `i'`). -/
def altProd {n : ℕ} (i i' : Fin n) (m : ℕ) : FreeGroup (Fin n) :=
  ((CoxeterSystem.alternatingWord i i' m).map FreeGroup.of).prod

/-- The braid relators of the Artin–Tits group of `M`: for each `i, j`, the alternating product of
length `M i j` ending in `j` times the inverse of the alternating product of length `M i j` ending
in `i`. -/
def artinRelators {n : ℕ} (M : CoxeterMatrix (Fin n)) : Set (FreeGroup (Fin n)) :=
  Set.range fun p : Fin n × Fin n => altProd p.1 p.2 (M p.1 p.2) * (altProd p.2 p.1 (M p.1 p.2))⁻¹

/-- The Artin–Tits group `B(W, S)` associated with the Coxeter matrix `M`. -/
abbrev ArtinGroup {n : ℕ} (M : CoxeterMatrix (Fin n)) := PresentedGroup (artinRelators M)

/-- The standard generator `σᵢ` of the Artin–Tits group. -/
def σ {n : ℕ} (M : CoxeterMatrix (Fin n)) (i : Fin n) : ArtinGroup M := PresentedGroup.of i

/-- The element of the Artin–Tits group represented by a braid word
`[(i₁, ε₁), …, (i_k, ε_k)]`, namely `σ_{i₁}^{ε₁} ⋯ σ_{i_k}^{ε_k}`. -/
def wordEval {n : ℕ} (M : CoxeterMatrix (Fin n)) (w : List (Fin n × ℤˣ)) : ArtinGroup M :=
  (w.map fun p => σ M p.1 ^ (p.2 : ℤ)).prod

/-- A braid word is reduced if it has minimal length among all words over `{σᵢ} ∪ {σᵢ⁻¹}`
representing the same element. -/
def IsReducedWord {n : ℕ} (M : CoxeterMatrix (Fin n)) (w : List (Fin n × ℤˣ)) : Prop :=
  ∀ w' : List (Fin n × ℤˣ), wordEval M w' = wordEval M w → w.length ≤ w'.length

/-- MathOverflow 217529: two reduced braid words for the same element of an Artin–Tits group with
the same sequence of generator indices have the same sequence of exponents. -/
theorem main :
    ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)) (w w' : List (Fin n × ℤˣ)),
      IsReducedWord M w → IsReducedWord M w' →
      wordEval M w = wordEval M w' →
      w.map Prod.fst = w'.map Prod.fst →
      w = w' := by
  sorry

end OMA.S_mo_217529
