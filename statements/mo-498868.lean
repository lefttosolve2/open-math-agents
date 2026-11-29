import Mathlib

/-!
# Oxtoby: a space is Baire iff player I has no winning strategy in the Choquet game

Source: https://mathoverflow.net/questions/498868
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question recalls Oxtoby's theorem: `X` is a Baire space if and only if the first player has
no winning strategy in the Choquet game on `X`, and asks how to prove that a (nonempty) Baire
space admits no winning strategy for the first player (the converse is called easy). `main` is
the full equivalence, for every topological space `X` (the question assumes `X` nonempty; the
statement below also holds, and is stated, without that assumption).

Conventions.
* Player I moves `U₀ ⊇ V₀ ⊇ U₁ ⊇ V₁ ⊇ ...`, all nonempty open sets; player II plays the `Vₙ`.
  Player I wins iff `⋂ Uₙ = ∅` (this equals `⋂ Vₙ` since the sets are nested).
* A strategy for player I is a map `σ` from finite lists `[V₀, ..., V_{n-1}]` of player II's moves
  to player I's next move `Uₙ = σ [V₀, ..., V_{n-1}]` (it depends on II's moves only, since I's own
  moves are determined by them).
* `LegalPos σ p`: the list `p` of II's moves is a legal sequence of replies against `σ`, i.e. each
  entry is a nonempty open subset of the previous move of I, `σ (p.take k)`.
* `LegalStrategy σ`: whenever the position is legal, `σ p` is a nonempty open set contained in II's
  last move.
* `WinningStrategy σ`: every infinite legal play of II against `σ` has `⋂ Uₙ = ∅`.
* `BaireSpace` is Mathlib's notion (countable intersections of dense open sets are dense).
-/

universe u

namespace OMA.S_mo_498868

/-- `p` is a legal list of replies of player II against the strategy `σ`. -/
def LegalPos {X : Type u} [TopologicalSpace X] (σ : List (Set X) → Set X)
    (p : List (Set X)) : Prop :=
  ∀ (k : ℕ) (V : Set X), p[k]? = some V →
    IsOpen V ∧ V.Nonempty ∧ V ⊆ σ (p.take k)

/-- `σ` always answers a legal position with a nonempty open subset of II's last move. -/
def LegalStrategy {X : Type u} [TopologicalSpace X] (σ : List (Set X) → Set X) : Prop :=
  ∀ p : List (Set X), LegalPos σ p →
    IsOpen (σ p) ∧ (σ p).Nonempty ∧ ∀ V, p.getLast? = some V → σ p ⊆ V

/-- Every infinite legal play of II against `σ` ends with `⋂ Uₙ = ∅`, where
`Uₙ = σ [V₀, ..., V_{n-1}]`. -/
def WinningStrategy {X : Type u} [TopologicalSpace X] (σ : List (Set X) → Set X) : Prop :=
  ∀ V : ℕ → Set X,
    (∀ n, IsOpen (V n) ∧ (V n).Nonempty ∧ V n ⊆ σ ((List.range n).map V)) →
    (⋂ n, σ ((List.range n).map V)) = ∅

theorem main : ∀ (X : Type u) [TopologicalSpace X], BaireSpace X ↔
    ¬ ∃ σ : List (Set X) → Set X, LegalStrategy σ ∧ WinningStrategy σ := by sorry

end OMA.S_mo_498868
