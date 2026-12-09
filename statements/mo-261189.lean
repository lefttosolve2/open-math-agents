import Mathlib

/-!
# Length *vs* table of characters

Source: https://mathoverflow.net/questions/261189 (Denis Serre, 2 February 2017; CC BY-SA)
Credit: @SirMacke

Question: "Let $G$ be a finite group. Its length $\ell(G)$ is the length $n$ of any Jordan-Hölder
filtration $1=G_n\subset\cdots\subset G_0=G$ ($G_i$ is normal in $G_{i-1}$ and $G_{i-1}/G_i$ is
simple). Can $\ell(G)$ be read (easily) in the table of characters of $G$ ?"

## Reading

"Can `ℓ(G)` be read in the character table" is stated as: `ℓ(G)` is determined by the character
table, i.e. two finite groups with the same character table have the same length. This is the
reading made explicit in the comments under the question (K. Buzzard: "to answer your question in
the negative you need two groups with the same character table but different lengths"). The word
"easily" (an explicit recipe) has no formal content and is not stated. The side question about
`p`-groups (whose length is `m` for order `p ^ m`) is a suggestion, not a separate claim.

## Encoding

* `irrCharacters G`: the characters `V.character : G → ℂ` of simple finite-dimensional complex
  representations `V : FDRep ℂ G` (the irreducible complex characters).
* `SameCharacterTable G H`: there are a bijection `e` between the conjugacy classes and a
  bijection `f` between the irreducible characters such that `f χ` takes on the class `e [g]` the
  value that `χ` takes on `[g]`, i.e. the two tables agree up to permuting rows and columns.
* `HasCompositionSeriesOfLength G n`: a chain `⊤ = G_0 ≥ G_1 ≥ ... ≥ G_n = ⊥` of subgroups with
  each `G_{i+1}` normal in `G_i` and `G_i / G_{i+1}` a simple group (Mathlib's `IsSimpleGroup`,
  which includes nontriviality). By Jordan-Hölder every finite group has such a chain and all of
  them have the same length `ℓ(G)`; the statement quantifies over any such chains, so it says the
  same thing as `ℓ(G) = ℓ(H)`.
-/

namespace OMA.S_mo_261189

/-- The irreducible complex characters of `G`: characters of simple finite-dimensional complex
representations. -/
def irrCharacters (G : Type) [Group G] : Set (G → ℂ) :=
  {χ | ∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧ V.character = χ}

/-- `G` and `H` have the same character table: bijections between conjugacy classes and between
irreducible characters that preserve every entry of the table. -/
def SameCharacterTable (G H : Type) [Group G] [Group H] : Prop :=
  ∃ (e : ConjClasses G ≃ ConjClasses H) (f : irrCharacters G ≃ irrCharacters H),
    ∀ (χ : irrCharacters G) (g : G) (h : H),
      e (ConjClasses.mk g) = ConjClasses.mk h → (f χ).1 h = χ.1 g

/-- `G` has a Jordan-Hölder (composition) series `⊤ = s 0 ≥ s 1 ≥ ... ≥ s n = ⊥` of length `n`:
each `s (i+1)` is a normal subgroup of `s i` with simple quotient `s i ⧸ s (i+1)`. -/
def HasCompositionSeriesOfLength (G : Type) [Group G] (n : ℕ) : Prop :=
  ∃ s : Fin (n + 1) → Subgroup G, s 0 = ⊤ ∧ s (Fin.last n) = ⊥ ∧
    ∀ i : Fin n, s i.succ ≤ s i.castSucc ∧
      ∃ hN : ((s i.succ).subgroupOf (s i.castSucc)).Normal,
        @IsSimpleGroup (s i.castSucc ⧸ (s i.succ).subgroupOf (s i.castSucc))
          (@QuotientGroup.Quotient.group _ _ _ hN)

/-- **MO 261189**: the length (composition length) of a finite group can be read from its
character table: finite groups with the same character table have the same length. -/
theorem main :
    ∀ (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H],
      SameCharacterTable G H →
      ∀ m n : ℕ, HasCompositionSeriesOfLength G m → HasCompositionSeriesOfLength H n →
        m = n := by
  sorry

end OMA.S_mo_261189
