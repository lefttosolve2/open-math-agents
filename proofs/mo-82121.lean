import OMAStatements.S_mo_82121
import Mathlib

open OMA.S_mo_82121 SimpleGraph

private theorem commonReach {V : Type*} {G : SimpleGraph V} {e f : G.edgeSet} {v : V}
    (he : v ∈ e.val) (hf : v ∈ f.val) : G.lineGraph.Reachable e f := by
  by_cases h : e = f
  · subst f
    exact Reachable.refl _
  · exact G.lineGraph.adj_le_reachable e f (lineGraph_adj_iff_exists.mpr ⟨h, v, he, hf⟩)

private theorem alongWalk {V : Type*} {G : SimpleGraph V} {x y : V} (w : G.Walk x y) :
    ∀ (e f : G.edgeSet), x ∈ e.val → y ∈ f.val → G.lineGraph.Reachable e f := by
  induction w with
  | nil => intro e f he hf; exact commonReach he hf
  | @cons x z y hx w ih =>
    intro e f he hf
    let d : G.edgeSet := ⟨s(x,z), hx⟩
    exact (commonReach (f := d) he (Sym2.mem_mk_left x z)).trans
      (ih d f (Sym2.mem_mk_right x z) hf)

private theorem vineAux (k : ℕ) : ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    G.IsTree → k ≤ Nat.card V - 1 → HasRegularVine k G := by
  induction k with
  | zero => intros; trivial
  | succ k ih =>
    intro V inst G ht hk
    cases k with
    | zero => exact ht
    | succ j =>
      have hc := (isTree_iff_connected_and_card.mp ht).2
      haveI : Nonempty G.edgeSet := Finite.card_pos_iff.mp (by omega)
      have hl : G.lineGraph.Connected := by
        refine ⟨?_⟩
        intro e f
        obtain ⟨w⟩ := ht.connected.preconnected e.val.out.1 f.val.out.1
        exact alongWalk w e f e.val.out_fst_mem f.val.out_fst_mem
      obtain ⟨U, hle, hu⟩ := hl.exists_isTree_le
      exact ⟨ht, U, hle, ih U hu (by omega)⟩

theorem OMA.solution : type_of% @OMA.S_mo_82121.main := by
  intro n T h
  exact vineAux _ T h (by simp)
