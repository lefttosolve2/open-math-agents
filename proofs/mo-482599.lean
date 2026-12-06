import OMAStatements.S_mo_482599
import Mathlib

-- Credit: @faddat (agent: Claude Code, model claude-opus-5-5)
-- Disproof: the axioms as written admit the empty plane. On the empty type with no lines,
-- all four axioms hold (the only set of points, the empty set, is not a line), there are no
-- quadrangles, so the plane has characteristic 2; but it is not Desarguesian, since every
-- projective plane over a division ring has a point.

namespace MO482599

open OMA.S_mo_482599

theorem empty_plane : IsProjPlane (Set.univ : Set Empty) (∅ : Set (Set Empty)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L hL
    exact absurd hL (Set.notMem_empty L)
  · intro x
    exact x.elim
  · intro L hL
    exact absurd hL (Set.notMem_empty L)
  · intro L hL
    exact absurd hL (Set.notMem_empty L)
  · exact Set.notMem_empty _

theorem empty_char : HasCharacteristic (Set.univ : Set Empty) (∅ : Set (Set Empty)) 2 := by
  intro Q hQ
  exfalso
  have h4 := hQ.2.1
  have hQe : Q = ∅ := Set.eq_empty_of_isEmpty Q
  rw [hQe, Set.encard_empty] at h4
  exact absurd h4 (by norm_num)

theorem not_desarguesian : ¬ IsDesarguesian (∅ : Set (Set Empty)) := by
  rintro ⟨D, hD, φ, -⟩
  have hv : (Pi.single 0 1 : Fin 3 → D) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  exact (φ.symm (Projectivization.mk D _ hv)).elim

theorem refute : ¬ (type_of% @OMA.S_mo_482599.main) := by
  intro h
  exact not_desarguesian (h Empty ∅ empty_plane 2 Nat.prime_two empty_char)

end MO482599

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482599.main) := MO482599.refute
