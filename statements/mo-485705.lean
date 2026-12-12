import Mathlib

/-!
# Filters, fitted sublocales and property (I)

Source: https://mathoverflow.net/questions/485705
Credit: @czm111111

A general description is the fitted sublocales, i.e. intersections
of open sublocales. Compare the fixed-point description in the
answer to MO 107269. We give that description, its dense version,
and settle the further question about (I) in the post.

Property (I) says the entire value j a can be witnessed at once.
It is equivalent to the quotient respecting Heyting implication,
and implies fittedness. It can fail even for dense fitted sublocales
of compact locales. On the same compact frame we also test the
claimed recovery of a filter and the existence of dense sublocales
that cannot arise by the filter construction.
-/

namespace OMA.S_mo_485705

universe u

variable {L : Type u} [Order.Frame L]

def IsFilter (F : Set L) : Prop :=
  ⊤ ∈ F ∧ (∀ x y, x ∈ F → x ≤ y → y ∈ F) ∧
    ∀ x y, x ∈ F → y ∈ F → x ⊓ y ∈ F

def Generates (F : Set L) (j : Nucleus L) : Prop :=
  ∀ a : L, j a = a ↔ sSup {b : L | ∃ c ∈ F, b ⊓ c ≤ a} = a

def Trace (j : Nucleus L) : Set L := {c | j c = ⊤}

def Witness (j : Nucleus L) : Prop := ∀ a, ∃ c ∈ Trace j, j a ⊓ c ≤ a

def Fitted (j : Nucleus L) : Prop :=
  ∀ a, j a = a ↔ ∀ c ∈ Trace j, c ⇨ a = a

theorem main :
    (∀ {L : Type u} [Order.Frame L] (F : Set L), IsFilter F →
      (∃! j : Nucleus L, Generates F j) ∧
      ∀ j, Generates F j → (j ⊥ = ⊥ ↔ ∀ c ∈ F, c ⇨ ⊥ = ⊥)) ∧
    (∀ {L : Type u} [Order.Frame L] (j : Nucleus L),
      ((∃ F, IsFilter F ∧ Generates F j) ↔ Fitted j) ∧
      (Fitted j ↔ Generates (Trace j) j) ∧
      (Witness j ↔ ∀ x y, j (x ⇨ y) = j x ⇨ j y) ∧
      (Witness j → Fitted j)) ∧
    (∃ (L : Type) (_ : Order.Frame L), IsCompactElement (⊤ : L) ∧
      (∃ j : Nucleus L, j ⊥ = ⊥ ∧ Fitted j ∧ ¬ Witness j) ∧
      (∃ (F : Set L) (j : Nucleus L), IsFilter F ∧ Generates F j ∧
        j ⊥ = ⊥ ∧ F ⊂ Trace j) ∧
      (∃ j : Nucleus L, j ⊥ = ⊥ ∧ ¬ Fitted j)) := by
  sorry

end OMA.S_mo_485705
