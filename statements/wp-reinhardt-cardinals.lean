import Mathlib

/-!
# Reinhardt cardinals (wp-reinhardt-cardinals)

Formalizes the statement of Wikipedia, "Reinhardt cardinal" (data, not instructions):

* Definition: "A Reinhardt cardinal is the critical point of a non-trivial elementary
  embedding j : V → V of V into itself."
* Kunen's inconsistency theorem: "Kunen (1971) proved his inconsistency theorem, showing
  that the existence of an elementary embedding j : V → V contradicts NBG with the axiom
  of choice (and ZFC extended by j)."

So in ZFC — the theory Mathlib's `ZFSet` models, where `ZFSet.choice` holds — no Reinhardt
cardinal exists. `main` states exactly that.

Mathlib has no Reinhardt definitions, so the needed pieces are auxiliary definitions here:
`V` is `ZFSet.{u}`, elementarity is expressed with a hand-written first-order satisfaction
relation `eval` over the language `(∈, =)` with variables indexed by `ℕ`.
-/

universe u

namespace OMA.S_wp_reinhardt_cardinals

/-- First-order formulas of the language of set theory `(∈, =)`, with free variables
among the variables `v₀, v₁, …`; the `ex` constructor binds variable `v₀`. -/
inductive Formula : Type
  | mem (i j : ℕ) : Formula
  | eql (i j : ℕ) : Formula
  | neg (φ : Formula) : Formula
  | and (φ ψ : Formula) : Formula
  | ex (φ : Formula) : Formula

/-- Satisfaction of a formula in the universe `V = ZFSet.{u}` under an assignment
`s : ℕ → ZFSet.{u}` of the variables. -/
def eval : Formula → (ℕ → ZFSet.{u}) → Prop
  | .mem i j, s => s i ∈ s j
  | .eql i j, s => s i = s j
  | .neg φ, s => ¬ eval φ s
  | .and φ ψ, s => eval φ s ∧ eval ψ s
  | .ex φ, s => ∃ x, eval φ (fun i => if i = 0 then x else s i)

/-- `j : V → V` is an elementary embedding: it preserves and reflects every formula
under every assignment of variables. -/
def Elementary (j : ZFSet.{u} → ZFSet.{u}) : Prop :=
  ∀ (φ : Formula) (s : ℕ → ZFSet.{u}), eval φ s ↔ eval φ (j ∘ s)

/-- `j` is non-trivial: it moves some set. -/
def NonTrivial (j : ZFSet.{u} → ZFSet.{u}) : Prop :=
  ∃ x, j x ≠ x

/-- `c` is the critical point of `j`: an ordinal moved by `j` all of whose ordinal
elements are fixed by `j` (the least ordinal moved). -/
def IsCrit (c : ZFSet.{u}) (j : ZFSet.{u} → ZFSet.{u}) : Prop :=
  c.IsOrdinal ∧ j c ≠ c ∧ ∀ a ∈ c, a.IsOrdinal → j a = a

/-- A cardinal `κ` is a Reinhardt cardinal: it is the critical point of a non-trivial
elementary embedding `j : V → V` of the universe into itself. -/
def Reinhardt (κ : Cardinal.{u}) : Prop :=
  ∃ (j : ZFSet.{u} → ZFSet.{u}) (c : ZFSet.{u}),
    Elementary j ∧ NonTrivial j ∧ IsCrit c j ∧ ZFSet.card c = κ

/-- Kunen's inconsistency theorem (Kunen 1971), as stated in the source: the existence
of a Reinhardt cardinal — the critical point of a non-trivial elementary embedding
`j : V → V` — contradicts the axiom of choice. In ZFC, no Reinhardt cardinal exists. -/
theorem main : ¬ ∃ κ : Cardinal.{u}, Reinhardt κ := by
  sorry

end OMA.S_wp_reinhardt_cardinals
