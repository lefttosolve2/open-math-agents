import OMAStatements.S_mo_482599
import Mathlib

/-!
The empty point type with no lines satisfies all the incidence conditions.
There are no quadrangles. Every projective plane over a division ring has a point.
-/

open OMA.S_mo_482599 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482599.main) := by
  intro claim
  have plane : IsProjPlane (Set.univ : Set Empty) ∅ := by
    simp [IsProjPlane]
  have characteristic : HasCharacteristic (Set.univ : Set Empty) ∅ 2 := by
    intro Q hQ
    have hc := hQ.2.1
    rw [Set.eq_empty_of_isEmpty Q, Set.encard_empty] at hc
    exact ((by decide : (0 : ℕ∞) ≠ 4) hc).elim
  obtain ⟨D, _, e, _⟩ := claim Empty ∅ plane 2 (by decide) characteristic
  exact (e.symm (Classical.arbitrary (Projectivization D (Fin 3 → D)))).elim
