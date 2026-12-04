import Mathlib

-- Credit: @menelikbaye-digitalmethod

/-!
# Minimum size of a uniform family forcing a monochromatic set

Source: https://mathoverflow.net/questions/289791 (Erel Segal-Halevi).

The items can be labeled by natural numbers since only the union of the
finitely many sets matters. The source asks for the smallest family size for
each uniformity. No closed form is conjectured. The alternating sum below
gives an exact finite test for each proposed size. A family of m sets of size
k uses at most k*m items. For a collection of colorings, count the k-sets
which meet both colors in every coloring in that collection. Choosing m of
those sets is the intersection term in inclusion-exclusion.
-/
namespace OMA.S_mo_289791

open Finset

def Mono {α : Type*} (color : α → Bool) (edge : Finset α) : Prop :=
  ∃ b : Bool, ∀ v ∈ edge, color v = b

def Forces {α : Type*} (family : Finset (Finset α)) : Prop :=
  ∀ color : α → Bool, ∃ edge ∈ family, Mono color edge

def Attained (k m : ℕ) : Prop :=
  ∃ family : Finset (Finset ℕ), family.card = m ∧
    (∀ edge ∈ family, edge.card = k) ∧ Forces family

noncomputable def commonEdges (k m : ℕ) (colors : Finset (Fin (k*m) → Bool)) :
    Finset (Finset (Fin (k*m))) := by
  classical
  exact (univ.powersetCard k).filter (fun edge => ∀ c ∈ colors, ¬ Mono c edge)

noncomputable def count (k m : ℕ) : ℤ :=
  ∑ colors ∈ (univ : Finset (Fin (k*m) → Bool)).powerset,
    (-1 : ℤ)^colors.card * ((commonEdges k m colors).card.choose m : ℤ)

theorem main : ∀ k : ℕ, 0 < k →
    (∀ m : ℕ, Attained k m ↔ 0 < count k m) ∧
    ∃ s ≤ (2*k-1).choose k, IsLeast {m | Attained k m} s ∧
      IsLeast {m | 0 < count k m} s := by
  sorry

end OMA.S_mo_289791
