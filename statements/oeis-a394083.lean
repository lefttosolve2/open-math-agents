import Mathlib

/-!
# Orientable genus of the complement of a cycle

Source: https://oeis.org/A394083, conjecture of Eric W. Weisstein (July 25, 2026).
Credit: @leyanpan

We use orientable rotation systems, as in the related path-complement statement
for A393289. In the range considered the graph is connected and each vertex has
at least two neighbours. A cycle on its neighbours gives the local rotation at
each vertex. Face boundaries are the orbits of the permutation of darts that
reverses a dart and then turns to the next neighbour. Euler's formula gives
the genus of the resulting cellular embedding. Minimizing over rotations gives
the orientable genus.
-/

namespace OMA.S_oeis_a394083

abbrev graph (n : ℕ) : SimpleGraph (Fin n) := (SimpleGraph.cycleGraph n)ᶜ

open Classical in
def IsRotation (n : ℕ) (rot : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ v, (rot v).IsCycle ∧
    (rot v).support = Finset.univ.filter (fun w => (graph n).Adj v w)

abbrev Dart (n : ℕ) := {p : Fin n × Fin n // (graph n).Adj p.1 p.2}

/-- The quotient identifies each dart with its successor around the face. -/
noncomputable def faceCount (n : ℕ) (rot : Fin n → Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (Quot (fun p q : Dart n => q.val = (p.val.2, rot p.val.2 p.val.1)))

/-- Attainable genera, using twice the Euler characteristic to count edges by darts. -/
def genera (n : ℕ) : Set ℤ :=
  {g | 0 ≤ g ∧ ∃ rot : Fin n → Equiv.Perm (Fin n), IsRotation n rot ∧
    2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (faceCount n rot : ℤ) = 4 - 4 * g}

theorem main : ∀ n : ℕ, 8 ≤ n →
    IsLeast (genera n) (if n = 10 then 3 else ⌈((n : ℚ)^2 - 9 * n + 12) / 12⌉) := by
  sorry

end OMA.S_oeis_a394083
