import OMAStatements.S_mo_211522
import Mathlib
open OMA.S_mo_211522 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211522.main) := by
  intro h
  let Γ : LGraph 1 := { V := Unit, E := Unit, src := fun _ => (), tgt := fun _ => (), lab := fun _ => 0 }
  have hc : Γ.IsCycle [((), true)] := by
    refine ⟨by simp, by simp, by simp, ?_, ?_⟩
    · exact List.isChain_singleton _
    · rfl
  have := h 1 0 Fin.elim0 Γ (fun i => i.elim0) {[((), true)]}
    (by simpa using hc) (fun e => ⟨[((), true)], rfl, by cases e; simp⟩)
  have hr : Set.range (Fin.elim0 : Fin 0 → FreeGroup (Fin 1)) = ∅ := Set.range_eq_empty _
  rw [hr, Subgroup.normalClosure_empty] at this
  have hmem : FreeGroup.of (0 : Fin 1) ∈ Subgroup.normalClosure (Γ.label '' {[((), true)]}) := by
    apply Subgroup.subset_normalClosure
    refine ⟨[((), true)], rfl, ?_⟩
    simp [LGraph.label, Γ]
  rw [this, Subgroup.mem_bot] at hmem
  exact FreeGroup.of_ne_one _ hmem
