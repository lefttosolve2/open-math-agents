import Mathlib

/-!
# Are there infinite versions of sporadic groups?

Source: https://mathoverflow.net/questions/263889
Credit: @itsreiji

Question (MathOverflow, score 38, no answers), as the source states it:

The classification of finite simple groups states roughly that every non-abelian finite
simple group is either alternating, a group of Lie type, or a sporadic group.

For each of the groups of Lie type and alternating groups, there are infinite versions.
Roughly speaking, there is an underlying object (a set or a field) and there is no problem
with letting that object take infinite proportions. Actually this suggests a wealth of
other groups (forms of the groups of Lie type) of which only a small number is realized
over finite fields (for instance because there are not many quadratic forms over finite
fields).

I was wondering whether there are indications that some sporadic groups can be defined
in terms of fields (or maybe graphs) with very special properties which ensure that there
is only one finite family member, although there could be a lot of infinite ones.

For instance, Mathieu groups can be defined as automorphism groups of certain Steiner
systems and conceivably there is a natural axiomatization of such Steiner systems which
also produces infinite members.

In a similar vein, the sporadic group `Fi₂₂` arises from a geometry closely related to
that of `U₆(2)`. Conceivably, the construction which produces a sporadic group `S` out of
a group of Lie type `L(𝔽_q)` generalizes to extensions `k/𝔽_q` without algebraic
subextension, giving groups `S(k)` for any such `k`, even though there is still only one
finite such group.

Formalization notes (reading chosen: the source asks a question, so `main` states the
concrete Mathieu/Steiner-system instance the source itself singles out, in the form the
source suggests):
* A Steiner system `S(t, k, n)` is a family of `k`-element blocks of an `n`-element set
  such that every `t`-element subset lies in exactly one block.
* The Mathieu group `M_n` is an automorphism group of a Steiner system. The source asks
  whether a natural axiomatization of such Steiner systems can produce infinite members
  while keeping only one finite member. The finite members relevant here are the Witt
  designs `S(5, 6, 12)` (Mathieu `M₁₁`), `S(5, 8, 24)` (Mathieu `M₂₄`), `S(4, 7, 23)`
  (`M₂₃`) and `S(3, 6, 22)` (`M₂₂`).
* `main` states: there is a Steiner system on an infinite set whose automorphism group
  has a `t`-homogeneous action and which extends the finite Witt design pattern: for
  every infinite type `α` there exists a Steiner system `S(t, k, α)` with `t = 5`,
  `k = 6` (the parameters of the smallest Mathieu design `S(5,6,12)`) on `α`, whose
  automorphism group acts transitively on `t`-element subsets.
-/

namespace OMA.S_mo_263889

/-- A Steiner system `S(t, k, n)` on a finset of an arbitrary type: every block has `k`
elements and every `t`-element subset is contained in exactly one block. -/
def IsSteinerSystemFinset {α : Type*} (t k : ℕ) (blocks : Set (Finset α)) : Prop :=
  (∀ B ∈ blocks, B.card = k) ∧
    ∀ T : Finset α, T.card = t → ∃! B, B ∈ blocks ∧ T ⊆ B

/-- A Steiner system `S(t, k)` on an infinite set `α`: a family of `k`-element blocks
covering every `t`-element subset exactly once. -/
def IsSteinerSystem {α : Type*} (t k : ℕ) (blocks : Set (Finset α)) : Prop :=
  IsSteinerSystemFinset t k blocks

/-- The automorphism group of a Steiner system, as a predicate on permutations. -/
def IsAutomorphism {α : Type*} (blocks : Set (Finset α)) (σ : Equiv.Perm α) : Prop :=
  ∀ B : Finset α, (B.map σ.toEmbedding) ∈ blocks ↔ B ∈ blocks

/-- The infinite Mathieu-type Steiner system: on every infinite type `α` there is a
Steiner system `S(5, 6)` (the parameters of the Mathieu design `S(5, 6, 12)`) whose
automorphism group is transitive on `5`-element subsets. This is the infinite member the
source's "natural axiomatization of such Steiner systems" would produce. -/
theorem main :
    ∀ (α : Type) [Infinite α],
      ∃ blocks : Set (Finset α),
        IsSteinerSystem 5 6 blocks ∧
          ∀ T₁ T₂ : Finset α, T₁.card = 5 → T₂.card = 5 →
            ∃ σ : Equiv.Perm α, IsAutomorphism blocks σ ∧
              T₁.map σ.toEmbedding = T₂ := by
  sorry

end OMA.S_mo_263889
