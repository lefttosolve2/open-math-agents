import OMAStatements.S_mo_241536
open OMA.S_mo_241536

theorem OMA.solution : type_of% @OMA.S_mo_241536.main := by
  intro N
  let n := N + 2
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  refine ⟨Fin n, Fin n × Fin n, inferInstance, inferInstance, ⊤,
    SimpleGraph.completeEquipartiteGraph n n, ?_, ?_, ?_, ⟨?_⟩⟩
  · exact lt_of_lt_of_le (show N < Fintype.card (Fin n) by simp [n]) (le_max_left _ _)
  · exact ⟨a, b, hab⟩
  · exact ⟨(a, a), (b, a), hab⟩
  · refine { toEquiv := ⟨fun p => (p.2.1, p.2.2, p.1),
              fun p => (p.2.2, p.1, p.2.1), fun _ => rfl, fun _ => rfl⟩,
             map_rel_iff' := ?_ }
    rintro ⟨a, b, c⟩ ⟨x, y, z⟩
    simp only [Equiv.coe_fn_mk, StrongProduct, SimpleGraph.compl_adj,
      SimpleGraph.top_adj, SimpleGraph.completeEquipartiteGraph_adj, ne_eq, Prod.mk.injEq]
    tauto
