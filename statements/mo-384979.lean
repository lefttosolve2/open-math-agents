import Mathlib

/-!
# Crossing choices on a cube

Source: https://mathoverflow.net/questions/384979
Credit: @kent234535

This addresses the explicit question whether the number of diagrams is
the number of path classes times two to the number of faces. Paths are
unoriented and unrooted. At each face the two permissible local choices
may be labelled arbitrarily. Rotation transports each label by a
bijection at the corresponding face, independent of the other labels.
-/

namespace OMA.S_mo_384979

abbrev Face := Fin 6
abbrev Tour := Fin 12 → Face
abbrev Choices := Face → Bool

def cubeTour : Tour := ![0, 2, 4, 1, 2, 5, 1, 3, 5, 0, 3, 4]

/-- The half-turn taking coordinates (x,y,z) to (−x,z,y). -/
def halfTurn : Face → Face := ![1, 0, 4, 5, 2, 3]

def UndirectedEdge (a b c d : Face) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def ValidTour (t : Tour) : Prop :=
  (∀ i, (t i).val / 2 ≠ (t (i + 1)).val / 2 ∧
    (t i).val / 2 ≠ (t (i + 2)).val / 2) ∧
  ∀ a b : Face, a.val / 2 ≠ b.val / 2 →
    ∃! i, UndirectedEdge (t i) (t (i + 1)) a b

def reverseAtThree (t : Tour) : Tour := fun i => t (3 - i)

/-- The interpretations of the rooted tours identify reverse readings
of the same path, and rotation acts on paths and their decorations. -/
theorem main : ∀ (G P : Type) [Group G] [Finite P] [MulAction G P]
    [MulAction G (P × Choices)] (r : G) (pathOf : Tour → P)
    (hreversal : pathOf (reverseAtThree cubeTour) = pathOf cubeTour)
    (hrotation : r • pathOf cubeTour = pathOf (halfTurn ∘ cubeTour))
    (hpath : ∀ (g : G) (p : P) (a : Choices), (g • (p, a)).1 = g • p)
    (hlocal : ∀ (p : P) (a b : Choices) (i : Face), a i = b i →
      (r • (p, a)).2 (halfTurn i) = (r • (p, b)).2 (halfTurn i)),
    ValidTour cubeTour ∧
    Nat.card (MulAction.orbitRel.Quotient G (P × Choices)) <
      Nat.card (MulAction.orbitRel.Quotient G P) * 2^6 := by
  sorry

end OMA.S_mo_384979
