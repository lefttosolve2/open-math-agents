import OMAReductions.R_opg_chords_of_longest_cycles_R2

-- Credit: @dogaozden

open OMA.S_opg_chords_of_longest_cycles in
theorem OMA.R_opg_chords_of_longest_cycles_R2.H1_holds :
    OMA.R_opg_chords_of_longest_cycles_R2.H1 := by
  intro V _ _ G hk hH u c hc
  classical
  have hn : 3 < Fintype.card V := hk.1
  -- minimum degree at least three
  have hdeg : ∀ x, 3 ≤ G.degree x := by
    intro x
    by_contra hlt
    push_neg at hlt
    set S := G.neighborFinset x with hS
    have hSc : S.card < 3 := by rw [hS, SimpleGraph.card_neighborFinset_eq_degree]; exact hlt
    have hcon := hk.2 S hSc
    have hxS : x ∉ S := by simp [hS]
    have hlt2 : (insert x S).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]
      have := Finset.card_insert_le x S
      omega
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    have hyx : y ≠ x := fun h => hy (h ▸ Finset.mem_insert_self x S)
    have hyS : y ∉ S := fun h => hy (Finset.mem_insert_of_mem h)
    let x' : ↥((↑S : Set V)ᶜ) := ⟨x, by simpa using hxS⟩
    let y' : ↥((↑S : Set V)ᶜ) := ⟨y, by simpa using hyS⟩
    obtain ⟨p⟩ := hcon.preconnected x' y'
    have hne : x' ≠ y' := fun h => hyx (congrArg Subtype.val h).symm
    have hl : 0 < p.length := by
      by_contra h0
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero (p := p) (by omega))
    have hadj := p.adj_getVert_succ hl
    rw [SimpleGraph.Walk.getVert_zero] at hadj
    have hz := (p.getVert 1).2
    have hadj' : G.Adj x (p.getVert 1).1 := by simpa [x'] using hadj
    exact hz (by simpa [hS] using hadj')
  -- the longest cycle has length n
  have hc1 : Fintype.card V ≠ 1 := by omega
  obtain ⟨a, h, hh⟩ := hH hc1
  have hhl := (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.1 hh).2
  have hge : Fintype.card V ≤ c.length := hhl ▸ hc.2 a h hh.isCycle
  have hnd := hc.1.support_nodup
  have htl : c.support.tail.length = c.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
  have hle : c.length ≤ Fintype.card V := htl ▸ hnd.length_le_card
  have hlen : c.length = Fintype.card V := le_antisymm hle hge
  -- every vertex lies on the cycle
  have hall : ∀ v, v ∈ c.support := by
    intro v
    have hfin : c.support.tail.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, htl, hlen]
    have : v ∈ c.support.tail.toFinset := hfin ▸ Finset.mem_univ v
    exact List.mem_of_mem_tail (List.mem_toFinset.1 this)
  -- more edges than the cycle has
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsum3 : 3 * Fintype.card V ≤ ∑ v, G.degree v := by
    have := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => hdeg v)
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] using this
  have hce : c.edges.toFinset.card ≤ Fintype.card V := by
    have := List.toFinset_card_le c.edges
    rw [SimpleGraph.Walk.length_edges, hlen] at this
    exact this
  have hlt : c.edges.toFinset.card < G.edgeFinset.card := by omega
  obtain ⟨e, he, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  induction e using Sym2.ind with
  | h x y =>
    have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.1 he
    exact ⟨x, y, hxy, hall x, hall y, fun h => hne (List.mem_toFinset.2 h)⟩
