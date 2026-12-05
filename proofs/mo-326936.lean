import OMAStatements.S_mo_326936

-- Proof against a statement another account has sent (pull request 129713); not merged yet.
-- Greedy colouring, by induction on the set of coloured vertices: a new vertex v sees at most
-- sum of w over its neighbours used colours, so range M minus them has at least w v colours.

theorem OMA.solution : type_of% @OMA.S_mo_326936.main := by
  classical
  intro V _ _ G _ w
  set M := Finset.univ.sup fun x => w x + ∑ u ∈ G.neighborFinset x, w u with hM
  have key : ∀ s : Finset V, ∃ c : V → Finset ℕ,
      (∀ v ∈ s, (c v).card = w v ∧ c v ⊆ Finset.range M) ∧
      (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → Disjoint (c u) (c v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
    | insert v s hvs ih =>
      obtain ⟨c, hc1, hc2⟩ := ih
      set U := (s.filter (fun u => G.Adj v u)).biUnion c with hU
      have hUcard : U.card ≤ ∑ u ∈ G.neighborFinset v, w u := by
        calc U.card ≤ ∑ u ∈ s.filter (fun u => G.Adj v u), (c u).card := Finset.card_biUnion_le
          _ = ∑ u ∈ s.filter (fun u => G.Adj v u), w u := by
              apply Finset.sum_congr rfl
              intro u hu
              exact (hc1 u (Finset.mem_filter.mp hu).1).1
          _ ≤ ∑ u ∈ G.neighborFinset v, w u := by
              apply Finset.sum_le_sum_of_subset
              intro u hu
              rw [SimpleGraph.mem_neighborFinset]
              exact (Finset.mem_filter.mp hu).2
      have hMv : w v + ∑ u ∈ G.neighborFinset v, w u ≤ M :=
        Finset.le_sup (f := fun x => w x + ∑ u ∈ G.neighborFinset x, w u) (Finset.mem_univ v)
      have havail : w v ≤ (Finset.range M \ U).card := by
        have := Finset.le_card_sdiff U (Finset.range M)
        rw [Finset.card_range] at this
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq havail
      refine ⟨Function.update c v T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [Function.update_self]
          exact ⟨hTcard, hTsub.trans Finset.sdiff_subset⟩
        · have hxv : x ≠ v := fun h => hvs (h ▸ hx)
          rw [Function.update_of_ne hxv]
          exact hc1 x hx
      · have hTU : ∀ u ∈ s, G.Adj v u → Disjoint T (c u) := by
          intro u hu hadj
          rw [Finset.disjoint_left]
          intro y hyT hyc
          have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩, hyc⟩
          exact (Finset.mem_sdiff.mp (hTsub hyT)).2 hyU
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact absurd hxy (G.irrefl)
        · have hyv : y ≠ x := fun h => hvs (h ▸ hy')
          rw [Function.update_self, Function.update_of_ne hyv]
          exact hTU y hy' hxy
        · have hxv : x ≠ y := fun h => hvs (h ▸ hx')
          rw [Function.update_self, Function.update_of_ne hxv]
          exact (hTU x hx' hxy.symm).symm
        · have hxv : x ≠ v := fun h => hvs (h ▸ hx')
          have hyv : y ≠ v := fun h => hvs (h ▸ hy')
          rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc2 x hx' y hy' hxy
  obtain ⟨c, hc1, hc2⟩ := key Finset.univ
  exact ⟨c, fun v => (hc1 v (Finset.mem_univ v)).1,
    fun u v huv => hc2 u (Finset.mem_univ u) v (Finset.mem_univ v) huv,
    fun v => (hc1 v (Finset.mem_univ v)).2⟩
