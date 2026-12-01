import OMAStatements.S_mo_211522
open OMA.S_mo_211522

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211522.main) := by
  intro h
  let G : LGraph 1 := { V := Unit, E := Unit, src := fun _ => (), tgt := fun _ => (), lab := fun _ => 0 }
  let c : List (G.E × Bool) := [((), true)]
  let r : Fin 0 → FreeGroup (Fin 1) := Fin.elim0
  have hc : G.IsCycle c := by simp [LGraph.IsCycle, c, G, LGraph.finish, LGraph.start, List.Chain']
  have eq := h 1 0 r G (fun i => Fin.elim0 i) {c} (by simpa using hc) (by
    intro e
    exact ⟨c, rfl, by cases e; simp [c]⟩)
  have hm : G.label c ∈ Subgroup.normalClosure (G.label '' ({c} : Set _)) := Subgroup.subset_normalClosure ⟨c, rfl, rfl⟩
  rw [eq, Set.range_eq_empty r, Subgroup.normalClosure_empty] at hm
  apply FreeGroup.of_ne_one (0 : Fin 1)
  simpa [LGraph.label, c, G] using hm
