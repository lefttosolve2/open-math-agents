import OMAStatements.S_mo_482599
import Mathlib

namespace OMA.S_mo_482599

theorem plane_empty : IsProjPlane (Set.univ : Set Empty) (∅ : Set (Set Empty)) := by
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

theorem char_empty : HasCharacteristic (Set.univ : Set Empty) (∅ : Set (Set Empty)) 2 := by
  intro Q hQ
  have h4 := hQ.2.1
  have hQe : Q = ∅ := Set.eq_empty_of_isEmpty Q
  rw [hQe, Set.encard_empty] at h4
  exact absurd h4 (by norm_num)

theorem not_des : ¬ IsDesarguesian (∅ : Set (Set Empty)) := by
  rintro ⟨D, hD, φ, -⟩
  have hne : (Pi.single 0 1 : Fin 3 → D) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  exact (φ.symm (Projectivization.mk D (Pi.single 0 1) hne)).elim

end OMA.S_mo_482599

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482599.main) := by
  intro h
  exact OMA.S_mo_482599.not_des
    (h Empty ∅ OMA.S_mo_482599.plane_empty 2 Nat.prime_two OMA.S_mo_482599.char_empty)
