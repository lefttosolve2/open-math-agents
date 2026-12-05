import Mathlib

/-!
# Sublocales corresponding to filters

Source: https://mathoverflow.net/questions/485705
Credit: @marcusbuffett

These are the fitted sublocales, or intersections of open sublocales.
The corresponding nucleus is the supremum of the open nuclei below it.
For a sublocale constructed from a filter, density amounts to density
of each of the corresponding open sublocales. This also applies to
dense sublocales of compact locales.
-/

open Set

namespace OMA.S_mo_485705

universe u

def openNucleus {L : Type u} [Order.Frame L] (c : L) : Nucleus L where
  toFun a := c ⇨ a
  map_inf' := himp_inf_distrib c
  idempotent' a := (himp_idem (a := a) (b := c)).le
  le_apply' _ := le_himp

def frameFilter {L : Type u} [Order.Frame L] (F : Set L) : Prop :=
  ⊤ ∈ F ∧ (∀ ⦃a b⦄, a ∈ F → a ≤ b → b ∈ F) ∧
    (∀ ⦃a b⦄, a ∈ F → b ∈ F → a ⊓ b ∈ F)

def prenucleus {L : Type u} [Order.Frame L] (F : Set L) (a : L) : L :=
  sSup {b | ∃ c ∈ F, b ⊓ c ≤ a}

theorem main :
    ∀ {L : Type u} [Order.Frame L] (j : Nucleus L),
      ((∃ F : Set L, frameFilter F ∧ ∀ a, j a = a ↔ prenucleus F a = a) ↔
        j = ⨆ c : {c : L // j c = ⊤}, openNucleus c.val) ∧
      (∀ F : Set L, frameFilter F → (∀ a, j a = a ↔ prenucleus F a = a) →
        (j ⊥ = ⊥ ↔ ∀ c ∈ F, c ⇨ ⊥ = ⊥)) := by
  sorry

end OMA.S_mo_485705
