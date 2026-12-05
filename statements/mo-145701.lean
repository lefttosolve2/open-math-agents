import Mathlib

/-! # Is the generation of rings by their units a question in K-theory?
https://mathoverflow.net/questions/145701

We formalize the matrix-generation property (P) from the question.  The theorem
records a rigorous necessary implication: (P) forces the coefficient ring to be
generated as a subring by its units.
-/
namespace OMA.S_mo_145701
open Matrix
abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R
abbrev GroupN (n : ℕ) (R : Type*) [CommRing R] := (Mat n R)ˣ
def integral {n : ℕ} {R : Type*} [CommRing R] (g : GroupN n R) : Prop :=
  ∃ h : GroupN n ℤ, g.val = h.val.map (Int.castRingHom R) ∧
    g.inv = h.inv.map (Int.castRingHom R)
def block {n t : ℕ} {R : Type*} [CommRing R] (p : Fin n → Fin t) (g : GroupN n R) : Prop :=
  ∀ i j, p i ≠ p j → g.val i j = 0 ∧ g.inv i j = 0
def P (R : Type*) [CommRing R] : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ t (p : Fin n → Fin t),
    Monotone p → Function.Surjective p →
      Subgroup.closure {g : GroupN n R | integral g ∨ block p g} = ⊤
theorem main : ∀ (R : Type*) [CommRing R] [IsDomain R],
    P R → Subring.closure {r : R | IsUnit r} = ⊤ := by sorry
end OMA.S_mo_145701
