import OMAStatements.S_mo_323897

namespace OMA.X_mo_323897

open OMA.S_mo_323897 SimpleGraph

variable {V C : Type*} {G : SimpleGraph V} {color : V → V → C} {wanted : V → C}

private theorem same_color
    (hs : ∀ u v, G.Adj u v → color u v = color v u)
    {M : G.Subgraph} (hm : Realizes color wanted M) {u v : V} (h : M.Adj u v) :
    wanted v = wanted u := by
  rw [← hm.2 v u (M.adj_symm h), ← hm.2 u v h, hs u v (M.adj_sub h)]

private def restrictMatching (hs : ∀ u v, G.Adj u v → color u v = color v u)
    (M : {M : G.Subgraph // Realizes color wanted M}) (a : C) :
    {L : (colorGraph G color wanted a).Subgraph // L.IsPerfectMatching} := by
  let L : (colorGraph G color wanted a).Subgraph := {
    verts := Set.univ
    Adj := fun (u v : {v : V // wanted v = a}) => M.1.Adj u.1 v.1
    adj_sub := by
      intro u v h
      change G.Adj u.1 v.1 ∧ color u.1 v.1 = a ∧ color v.1 u.1 = a
      exact ⟨M.1.adj_sub h, (M.2.2 _ _ h).trans u.2, (M.2.2 _ _ (M.1.adj_symm h)).trans v.2⟩
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun _ _ h => M.1.adj_symm h⟩ }
  refine ⟨L, Subgraph.isPerfectMatching_iff.mpr fun u => ?_⟩
  obtain ⟨v, hv, huniq⟩ := Subgraph.isPerfectMatching_iff.mp M.2.1 u.1
  refine ⟨⟨v, (same_color hs M.2 hv).trans u.2⟩, hv, fun w hw => ?_⟩
  exact Subtype.ext (huniq w.1 hw)

private def joinMatchings
    (L : (a : C) → {L : (colorGraph G color wanted a).Subgraph // L.IsPerfectMatching}) :
    {M : G.Subgraph // Realizes color wanted M} := by
  let M : G.Subgraph := {
    verts := Set.univ
    Adj := fun u v => ∃ (a : C) (hu : wanted u = a) (hv : wanted v = a), (L a).1.Adj ⟨u, hu⟩ ⟨v, hv⟩
    adj_sub := fun ⟨a, hu, hv, h⟩ => ((L a).1.adj_sub h).1
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun _ _ ⟨a, hu, hv, h⟩ => ⟨a, hv, hu, (L a).1.adj_symm h⟩⟩ }
  refine ⟨M, Subgraph.isPerfectMatching_iff.mpr (fun u => ?_), fun u v h => ?_⟩
  · obtain ⟨v, hv, huniq⟩ := Subgraph.isPerfectMatching_iff.mp (L (wanted u)).2 ⟨u, rfl⟩
    refine ⟨v.1, ⟨wanted u, rfl, v.2, hv⟩, fun w hw => ?_⟩
    rcases hw with ⟨a, rfl, hw, he⟩
    exact congrArg Subtype.val (huniq ⟨w, hw⟩ he)
  · obtain ⟨a, hu, hv, he⟩ := h
    exact ((L a).1.adj_sub he).2.1.trans hu.symm

end OMA.X_mo_323897

open OMA.S_mo_323897 OMA.X_mo_323897 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_323897.main := by
  intro n k G color wanted hs
  refine ⟨⟨restrictMatching hs, joinMatchings, ?_, ?_⟩⟩
  · intro M
    apply Subtype.ext
    refine Subgraph.ext (M.2.1.2.verts_eq_univ.symm) ?_
    funext u v
    apply propext
    constructor
    · rintro ⟨a, hu, hv, h⟩
      exact h
    · intro h
      exact ⟨wanted u, rfl, same_color hs M.2 h, h⟩
  · intro L
    funext a
    apply Subtype.ext
    refine Subgraph.ext ((L a).2.2.verts_eq_univ.symm) ?_
    funext u v
    apply propext
    constructor
    · rintro ⟨b, hb, hv, h⟩
      have heq : b = a := hb.symm.trans u.2
      cases heq
      exact h
    · intro h
      exact ⟨a, u.2, v.2, h⟩
