import OMAReductions.R_Erdos567_erdos_567_parts_iii_R1

open SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_iii_R1.H1 := by
  unfold OMA.R_Erdos567_erdos_567_parts_iii_R1.H1
  rintro ⟨C₀, hC₀, hH⟩
  refine ⟨(C₀ : ℝ), by exact_mod_cast (show 0 < C₀ by omega), ?_⟩
  have gen : ∀ (n : ℕ) (H : SimpleGraph (Fin n)), (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3) H ≤ C₀ * H.edgeSet.ncard := by
    intro n H hadj
    have hR : SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3) H ≤
        C₀ * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card := by
      unfold SimpleGraph.graphRamsey
      apply Nat.sInf_le
      intro C
      rcases hH n H hadj C with ⟨f, hf, h01, h12, h23, h34, h40, h02, h13⟩ | ⟨g, hg, hgC⟩
      · left
        refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
        intro a b h
        simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj, SimpleGraph.cycleGraph_adj] at h
        fin_cases a <;> fin_cases b <;> (try simp at h) <;>
          first
          | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm
          | exact h34 | exact h34.symm | exact h40 | exact h40.symm | exact h02 | exact h02.symm
          | exact h13 | exact h13.symm | exact absurd h (by decide)
      · right
        refine ⟨⟨⟨g, ?_⟩, hg⟩⟩
        intro u w h
        exact (SimpleGraph.compl_adj _ _ _).mpr ⟨fun e => H.ne_of_adj h (hg e), hgC u w h⟩
    have hm : (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card ≤
        H.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      apply Finset.card_le_card_of_injOn (fun q : Fin n × Fin n => s(q.1, q.2))
      · intro q hq
        try rw [Finset.mem_coe] at hq
        try rw [Finset.mem_coe]
        exact Set.mem_toFinset.mpr (H.mem_edgeSet.mpr (Finset.mem_filter.mp hq).2.2)
      · intro q hq r hr hqr
        try rw [Finset.mem_coe] at hq hr
        have hq' := (Finset.mem_filter.mp hq).2.1
        have hr' := (Finset.mem_filter.mp hr).2.1
        rcases Sym2.eq_iff.mp hqr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso
          rw [h1, h2] at hq'
          exact lt_asymm hq' hr'
    exact le_trans hR (Nat.mul_le_mul_left _ hm)
  intro n H _ hdeg
  have hadj : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w := fun v =>
    (H.degree_pos_iff_exists_adj v).mp (hdeg v)
  exact_mod_cast gen n H hadj
