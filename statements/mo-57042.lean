import Mathlib

/-!
Source: https://mathoverflow.net/questions/57042

The two proposed restrictions of the fifth fundamental weight occur in the
question about embeddings of the compact group G₂ into Spin(15). In both
cases the restriction of the complexified 15-dimensional vector representation
is the complexified adjoint representation plus a trivial summand.

The theorem uses the vector covering presentation of Spin(15): the target
group comes with its surjective covering homomorphism onto the concrete
matrix group SO(15). It works for any such covering and any connected
source group, including compact G₂. Isomorphism of the restrictions is
expressed by an invertible complex matrix intertwining the two vector actions.
-/

namespace OMA.S_mo_57042

abbrev SO15 := Matrix.specialOrthogonalGroup (Fin 15) ℝ

abbrev ComplexMatrix := Matrix (Fin 15) (Fin 15) ℂ

/-- The complexified vector action of an element of SO(15). -/
def complexVector (q : SO15) : ComplexMatrix :=
  Complex.ofRealHom.mapMatrix (q : Matrix (Fin 15) (Fin 15) ℝ)

/-- The restriction of the vector representation determines the lift up to
conjugacy. In particular the branch in the fifth fundamental weight cannot
give two nonconjugate embeddings with the prescribed decomposition. -/
theorem main :
    ∀ {G H : Type} [Group G] [TopologicalSpace G] [PreconnectedSpace G]
      [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      (p : H →* SO15), IsCoveringMap p → Function.Surjective p →
      ∀ (f g : G →* H), Continuous f → Continuous g →
      ((∃ T : ComplexMatrix, IsUnit T ∧
          ∀ x, T * complexVector (p (f x)) = complexVector (p (g x)) * T) ↔
       ∃ k : H, ∀ x, k * f x * k⁻¹ = g x) := by
  sorry

end OMA.S_mo_57042
