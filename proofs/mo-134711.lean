import OMAStatements.S_mo_134711

open OMA.S_mo_134711

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134711.main) := by
  intro h
  let G : SimpleGraph Empty := ⊥
  have hp : IsPlanar G := by
    refine ⟨(fun v => nomatch v), ?_, ?_, ?_⟩
    · intro u
      cases u
    · intro u
      cases u
    · intro u
      cases u
  have hb : G.IsBipartite := by
    apply SimpleGraph.Colorable.of_isEmpty
  have hk : IsKVertexConnected G 3 := by
    intro S hS
    left
    intro u
    exact Empty.elim u.val
  obtain ⟨a, _⟩ := @h Empty inferInstance inferInstance G (fun u => nomatch u)
    hp (fun u => nomatch u) hb hk
  cases a
