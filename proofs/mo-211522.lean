import OMAStatements.S_mo_211522
import Mathlib

open OMA.S_mo_211522 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211522.main) := by
  intro h
  let Γ : LGraph 1 :=
    { V := Unit, E := Unit, src := fun _ => (), tgt := fun _ => (), lab := fun _ => 0 }
  have key := h 1 0 Fin.elim0 Γ (fun i => i.elim0) {[((), true)]}
    (by
      intro c hc
      rw [Set.mem_singleton_iff] at hc
      subst hc
      refine ⟨by simp, by simp, by simp, List.IsChain.singleton _, ?_⟩
      rfl)
    (by intro e; exact ⟨[((), true)], rfl, by simp only [List.map_cons, List.map_nil, List.mem_singleton]; rfl⟩)
  rw [Set.range_eq_empty, Subgroup.normalClosure_empty, Set.image_singleton] at key
  have hmem : Γ.label [((), true)] ∈ Subgroup.normalClosure {Γ.label [((), true)]} :=
    Subgroup.subset_normalClosure rfl
  rw [key, Subgroup.mem_bot] at hmem
  have : Γ.label [((), true)] = FreeGroup.of 0 := by
    simp [LGraph.label, Γ]
  rw [this] at hmem
  exact FreeGroup.of_ne_one 0 hmem
