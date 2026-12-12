import OMAReductions.R_opg_chords_of_longest_cycles_R2_H2_R1

/-!
An external path between the endpoints of a cycle edge would allow that edge to be
replaced by a longer path. Thus consecutive cycle vertices cannot attach to the same
off-cycle component. Split the residual cases by whether a cycle vertex attaches to
more than one such component.
-/

namespace OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H2_R1

open SimpleGraph OMA.S_opg_chords_of_longest_cycles

private theorem no_external_splice {V : Type} {G : SimpleGraph V} {u x y : V}
    (c : G.Walk u u) (hc : c.IsCycle) (hx : x ∉ c.support) (hy : y ∉ c.support)
    (hxu : G.Adj x u) (hpy : G.Adj c.penultimate y)
    (hreach : (G.induce {v : V | v ∉ c.support}).Reachable ⟨y, hy⟩ ⟨x, hx⟩) :
    ∃ d : G.Walk x x, d.IsCycle ∧ c.length < d.length := by
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  let incl : G.induce {v : V | v ∉ c.support} →g G := ⟨Subtype.val, fun h => h⟩
  let q : G.Walk y x := p.map incl
  have hq : q.IsPath := hp.map Subtype.val_injective
  have hdisj : c.dropLast.support.Disjoint q.support := by
    intro z hzc hzq
    rw [Walk.support_map] at hzq
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hzq
    change v.val = z at hv
    apply v.property
    rw [hv, ← Walk.support_dropLast_concat hc.not_nil]
    exact List.mem_append_left _ hzc
  let t := c.dropLast.append (Walk.cons hpy q)
  have ht : t.IsPath := by
    apply Walk.IsPath.mk'
    rw [Walk.support_append]
    exact hc.isPath_dropLast.support_nodup.append hq.support_nodup hdisj
  let d := Walk.cons hxu t
  have hdlen : d.length = c.length + q.length + 1 := by
    dsimp only [d, t]
    rw [Walk.length_cons, Walk.length_append, Walk.length_cons, Walk.length_dropLast]
    have := hc.three_le_length
    omega
  refine ⟨d, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa [d] using ht
  · rw [hdlen]
    have := hc.three_le_length
    omega
  · omega

private theorem separated_attachments {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (c : G.Walk u u) (hc : IsLongestCycle c) :
    ∀ a (ha : a ∈ c.support) (x y : {v : V // v ∉ c.support}),
      G.Adj a x → G.Adj (c.rotate a ha).penultimate y →
        ¬ (G.induce {v : V | v ∉ c.support}).Reachable y x := by
  intro a ha x y hax hay hreach
  let r := c.rotate a ha
  have hx : x.val ∉ r.support := fun h => x.property ((c.mem_support_rotate_iff a ha).mp h)
  have hy : y.val ∉ r.support := fun h => y.property ((c.mem_support_rotate_iff a ha).mp h)
  let incl : (G.induce {v : V | v ∉ c.support}) →g (G.induce {v : V | v ∉ r.support}) :=
    ⟨fun v => ⟨v.val, fun h => v.property ((c.mem_support_rotate_iff a ha).mp h)⟩, fun h => h⟩
  obtain ⟨d, hd, hlen⟩ := no_external_splice r (hc.1.rotate ha) hx hy hax.symm hay (hreach.map incl)
  exact (not_lt_of_ge (hc.2 x.val d hd)) (by simpa [r] using hlen)

/-- Each cycle vertex attaches to just one off-cycle component. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsKConnected G 3 → ¬ G.IsHamiltonian → ¬ G.IsRegularOfDegree 3 →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      (∀ a ∈ c.support, ∃ x : {v : V // v ∉ c.support}, G.Adj a x) →
      (∀ a (ha : a ∈ c.support) (x y : {v : V // v ∉ c.support}),
        G.Adj a x → G.Adj (c.rotate a ha).penultimate y →
        ¬ (G.induce {v : V | v ∉ c.support}).Reachable y x) →
      (∀ a ∈ c.support, ∀ x y : {v : V // v ∉ c.support}, G.Adj a x → G.Adj a y →
        (G.induce {v : V | v ∉ c.support}).Reachable x y) →
      HasChord c

/-- Some cycle vertex joins two different off-cycle components. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsKConnected G 3 → ¬ G.IsHamiltonian → ¬ G.IsRegularOfDegree 3 →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      (∀ a ∈ c.support, ∃ x : {v : V // v ∉ c.support}, G.Adj a x) →
      (∀ a (ha : a ∈ c.support) (x y : {v : V // v ∉ c.support}),
        G.Adj a x → G.Adj (c.rotate a ha).penultimate y →
        ¬ (G.induce {v : V | v ∉ c.support}).Reachable y x) →
      (∃ a ∈ c.support, ∃ x y : {v : V // v ∉ c.support}, G.Adj a x ∧ G.Adj a y ∧
        ¬ (G.induce {v : V | v ∉ c.support}).Reachable x y) →
      HasChord c

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R2_H2_R1.H2 := by
  classical
  intro h1 h2 V _ _ G _ hG hham hregular u c hc hout
  have hattach (a : V) (ha : a ∈ c.support) : ∃ x : {v : V // v ∉ c.support}, G.Adj a x := by
    obtain ⟨x, hx, hxc⟩ := hout a ha
    exact ⟨⟨x, hxc⟩, hx⟩
  have hseparate := separated_attachments c hc
  by_cases hsingle : ∀ a ∈ c.support, ∀ x y : {v : V // v ∉ c.support}, G.Adj a x → G.Adj a y →
      (G.induce {v : V | v ∉ c.support}).Reachable x y
  · exact h1 V G hG hham hregular u c hc hattach hseparate hsingle
  · push_neg at hsingle
    exact h2 V G hG hham hregular u c hc hattach hseparate hsingle

end OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H2_R1
