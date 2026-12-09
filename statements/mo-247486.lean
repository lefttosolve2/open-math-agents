import Mathlib

/-!
# Is the bounded coset poset of a boolean interval of finite groups, Cohen-Macaulay?

Source: https://mathoverflow.net/questions/247486
Credit: @SirMacke

Question (Sebastien Palcoux, MathOverflow 247486, 2016). "Let `[H,G]` be a boolean interval of
finite groups and let `Ĉ(H,G)` be its bounded coset poset (i.e. the poset of cosets `Kg` with
`K ∈ [H,G]`, bounded below by `∅` and bounded above by `G`). Question: Is `Ĉ(H,G)`
Cohen-Macaulay?" `main` states the affirmative answer.

Formalization notes:
* The interval `[H, G]` is `Set.Icc H ⊤` in the lattice `Subgroup G`; "boolean" means it is
  order isomorphic to the subset lattice `Finset (Fin n)` of an `n`-element set, for some `n`
  (same convention as `statements/mo-239974.lean`, by the same author's question series).
* The cosets `Kg` are right cosets `{k * g | k ∈ K}` as subsets of `G`, ordered by inclusion.
  `Ĉ(H,G)` is these sets together with `∅` (the coset `G = ⊤ * 1` is already among them).
* Cohen-Macaulay (Björner, Garsia, Stanley, Wachs "Poset topology"): a bounded poset is
  Cohen-Macaulay when the order complex `Δ` of its proper part (here: the cosets other than `G`;
  `∅` is not a coset) is Cohen-Macaulay, i.e. (Reisner) for every face `F` of `Δ` (including the
  empty face) and every `i < dim lk_Δ F`, the reduced simplicial homology `H̃_i(lk_Δ F; k)`
  vanishes. Here `lk_Δ F = {σ ∈ Δ | σ ∩ F = ∅, σ ∪ F ∈ Δ}` and `dim lk_Δ F` is one less than
  the largest size of a face of the link.
* Reduced homology is written out by hand (Mathlib has no simplicial homology of an abstract
  simplicial complex): chains are finitely supported `k`-combinations of faces, the boundary of a
  chain `σ = {v₀ < ⋯ < v_m}` is `∑ⱼ (-1)^j (σ \ {vⱼ})` (the sign of `v` is `(-1)` to the number of
  elements of `σ` below `v`), and the empty face sits in degree `-1` (reduced homology). The
  statement `H̃_{m-1}(S; k) = 0` (faces of size `m` are in degree `m-1`) is `ReducedAcyclicAt`:
  every cycle supported on size-`m` faces of `S` is the boundary of a chain supported on
  size-`(m+1)` faces of `S`.
* The source does not name the coefficients. The unqualified notion (the one given by the
  EL-labelings of the source paper, arXiv:1604.06765, Theorem 1.6) is Cohen-Macaulay over `ℤ`,
  equivalently over every field; `main` asks it over every field `k`.
-/

namespace OMA.S_mo_247486

open Classical

universe u

/-- The order complex of a poset: its faces are the finite chains (including `∅`). -/
def orderComplex (Q : Type*) [PartialOrder Q] : Set (Finset Q) :=
  {σ | IsChain (· ≤ ·) (σ : Set Q)}

/-- The link of a face `F` in a family of faces `S`. -/
def link {Q : Type*} (S : Set (Finset Q)) (F : Finset Q) : Set (Finset Q) :=
  {σ | σ ∈ S ∧ Disjoint σ F ∧ σ ∪ F ∈ S}

/-- The simplicial boundary map on chains of finite chains of a poset:
`σ ↦ ∑_{v ∈ σ} (-1)^{#{u ∈ σ | u < v}} (σ \ {v})`. -/
noncomputable def boundary (Q : Type*) [PartialOrder Q] (k : Type*) [Field k] :
    (Finset Q →₀ k) →ₗ[k] (Finset Q →₀ k) :=
  Finsupp.linearCombination k fun σ : Finset Q =>
    ∑ v ∈ σ, ((-1 : k) ^ (σ.filter (· < v)).card) • Finsupp.single (σ.erase v) (1 : k)

/-- `H̃_{m-1}(S; k) = 0`, for a family `S` of finite chains of `Q` closed under subsets:
every `k`-chain supported on faces of `S` of size `m` with zero boundary is the boundary of a
`k`-chain supported on faces of `S` of size `m + 1`. -/
def ReducedAcyclicAt {Q : Type*} [PartialOrder Q] (k : Type*) [Field k]
    (S : Set (Finset Q)) (m : ℕ) : Prop :=
  ∀ c : Finset Q →₀ k, (∀ σ ∈ c.support, σ ∈ S ∧ σ.card = m) → boundary Q k c = 0 →
    ∃ d : Finset Q →₀ k, (∀ σ ∈ d.support, σ ∈ S ∧ σ.card = m + 1) ∧ boundary Q k d = c

/-- A poset `Q` is Cohen-Macaulay over `k` when its order complex is (Reisner's criterion):
for every face `F` and every `i < dim lk F`, `H̃_i(lk F; k) = 0`. With `m = i + 1` the size of
faces in degree `i`, `i < dim lk F` means some face of `lk F` has more than `m` elements. -/
def IsCohenMacaulay (Q : Type*) [PartialOrder Q] (k : Type*) [Field k] : Prop :=
  ∀ F ∈ orderComplex Q, ∀ m : ℕ, (∃ σ ∈ link (orderComplex Q) F, m < σ.card) →
    ReducedAcyclicAt k (link (orderComplex Q) F) m

/-- The bounded coset poset `Ĉ(H, G)`: the right cosets `Kg` (`K ∈ [H, G]`, `g ∈ G`) as subsets
of `G`, together with `∅`, ordered by inclusion. -/
def boundedCosetPoset {G : Type u} [Group G] (H : Subgroup G) : Set (Set G) :=
  {S | S = ∅ ∨ ∃ K : Subgroup G, H ≤ K ∧ ∃ g : G, S = (fun x => x * g) '' (K : Set G)}

/-- The proper part of `Ĉ(H, G)`: its elements other than the bottom `∅` and the top `G`. -/
def properPart {G : Type u} [Group G] (H : Subgroup G) : Set (Set G) :=
  {S | S ∈ boundedCosetPoset H ∧ S ≠ ∅ ∧ S ≠ Set.univ}

/-- `Ĉ(H, G)` is Cohen-Macaulay over `k`: the order complex of its proper part is. -/
def BoundedCosetPosetIsCM {G : Type u} [Group G] (H : Subgroup G) (k : Type*) [Field k] : Prop :=
  IsCohenMacaulay (properPart H) k

theorem main : ∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G) (n : ℕ)
    (_ : Set.Icc H ⊤ ≃o Finset (Fin n)) (k : Type) [Field k],
    BoundedCosetPosetIsCM H k := by
  sorry

end OMA.S_mo_247486
