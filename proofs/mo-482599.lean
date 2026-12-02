import OMAStatements.S_mo_482599
import Mathlib

open OMA.S_mo_482599 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482599.main) := by
  intro h
  have h1 : IsProjPlane (Set.univ : Set Empty) (∅ : Set (Set Empty)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro L hL; exact absurd hL (Set.notMem_empty L)
    · intro x; cases x
    · intro L hL; exact absurd hL (Set.notMem_empty L)
    · intro L hL; exact absurd hL (Set.notMem_empty L)
    · exact Set.notMem_empty _
  have h2 : HasCharacteristic (Set.univ : Set Empty) (∅ : Set (Set Empty)) 3 := by
    intro Q hQ
    exfalso
    have h4 := hQ.2.1
    rw [Set.eq_empty_of_isEmpty Q] at h4
    simp at h4
  obtain ⟨D, inst, φ, _⟩ := h Empty ∅ h1 3 Nat.prime_three h2
  have hne : (fun _ : Fin 3 => (1:D)) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  exact (φ.symm (Projectivization.mk D _ hne)).elim
