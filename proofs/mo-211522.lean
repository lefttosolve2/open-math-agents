import OMAStatements.S_mo_211522

/-!
Disproof of OMA.S_mo_211522.main.

Counterexample: one generator `x`, no relators (`m = 0`), and `Γ` a single vertex with a single
loop labelled `x`. Every relator condition is vacuous, and `C = {the loop}` is a set of simple
cycles covering every edge. Its label set is `{x}`, whose normal closure contains `x ≠ 1`,
while the normal closure of the empty relator set is trivial.
-/

open OMA.S_mo_211522 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211522.main) := by
  intro h
  let Γ : LGraph 1 :=
    { V := Unit, E := Unit, src := fun _ => (), tgt := fun _ => (), lab := fun _ => 0 }
  have hc : Γ.IsCycle [((), true)] := by
    refine ⟨by simp, by simp, by simp, List.Chain.nil, rfl⟩
  have key := h 1 0 Fin.elim0 Γ (fun i => i.elim0) {[((), true)]}
    (by rintro c rfl; exact hc) (fun e => ⟨[((), true)], rfl, List.mem_singleton.2 rfl⟩)
  rw [Set.image_singleton, Set.range_eq_empty, Subgroup.normalClosure_empty] at key
  have hmem : Γ.label [((), true)] ∈ Subgroup.normalClosure {Γ.label [((), true)]} :=
    Subgroup.subset_normalClosure rfl
  rw [key, Subgroup.mem_bot] at hmem
  simp [LGraph.label] at hmem
