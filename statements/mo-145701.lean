import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Generation by units and integral general linear groups

Source: https://mathoverflow.net/questions/145701
Credit: @thatoneguy006

The source asks whether generation of an integral domain by its units implies
property P. This file takes the every-rank version of P explicitly asked in the
source. It is equivalent to testing just the partition into singleton blocks,
since the corresponding diagonal subgroup is included in every block-diagonal
subgroup.
-/

namespace OMA.S_mo_145701

open Matrix

/-- The generators from integral matrices and from the singleton partition. -/
def generators (R : Type) [CommRing R] (n : ℕ) : Set (GL (Fin n) R) :=
  Set.range (GeneralLinearGroup.map (n := Fin n) (Int.castRingHom R)) ∪
    {g | ∀ i j : Fin n, i ≠ j → g i j = 0}

/-- Property P with a universal quantifier over matrix ranks. -/
def everyRankGeneration (R : Type) [CommRing R] : Prop :=
  ∀ n : ℕ, Subgroup.closure (generators R n) = ⊤

/-- Ring generation by units does not imply the every-rank generation property. -/
theorem main :
    ¬ (∀ (R : Type) [CommRing R] [IsDomain R],
      Subring.closure (Set.range fun u : Rˣ => (u : R)) = ⊤ →
        everyRankGeneration R) := by
  sorry

end OMA.S_mo_145701
