import Mathlib

/-!
# The Burnside identity for orientation reversal

Source: https://arxiv.org/abs/2611.34425, Lemma 2.2, Kerem Kat.

This formalizes the finite-involution counting argument in Lemma 2.2 after the
paper identifies abstract fullerene classes with orbits of orientation reversal.
The elements of the original finite type represent oriented classes, the orbits
represent ordinary classes, and the fixed points represent achiral classes.
The order serves only to choose the smaller representative of each orbit.
-/

namespace OMA.S_arxiv_2611_34425

def orbitRep {α : Type} [LinearOrder α] (f : α → α) (x : α) : α := min x (f x)

def ordinaryCount {α : Type} [Fintype α] [LinearOrder α] (f : α → α) : ℕ :=
  (Finset.univ.image (orbitRep f)).card

def achiralCount {α : Type} [Fintype α] [LinearOrder α] (f : α → α) : ℕ :=
  (Finset.univ.filter fun x => f x = x).card

theorem main : ∀ (α : Type) [Fintype α] [LinearOrder α] (f : α → α),
    Function.Involutive f →
    achiralCount f = 2 * ordinaryCount f - Fintype.card α ∧
      ordinaryCount f = (Fintype.card α + achiralCount f) / 2 := by
  sorry

end OMA.S_arxiv_2611_34425