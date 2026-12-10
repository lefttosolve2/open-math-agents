import OMAStatements.S_mo_354165

theorem OMA.solution : type_of% @OMA.S_mo_354165.main := by
  intro G h
  let valid (n : ℕ) : Set (ℕ → Fin 4) :=
    {c | ∀ u v, u < n → v < n → G.Adj u v → c u ≠ c v}
  have closed (n : ℕ) : IsClosed (valid n) := by
    simp only [valid, Set.ofPred_forall]
    refine isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    change IsClosed (Set.preimage (fun c : ℕ → Fin 4 => (c u, c v))
      {p : Fin 4 × Fin 4 | p.1 ≠ p.2})
    exact (isClosed_discrete {p : Fin 4 × Fin 4 | p.1 ≠ p.2}).preimage
      ((continuous_apply u).prodMk (continuous_apply v))
  have inhabited (n : ℕ) : (valid n).Nonempty := by
    obtain ⟨c⟩ := h n
    refine ⟨fun u => if hu : u < n then c ⟨u, hu⟩ else 0, ?_⟩
    intro u v hu hv huv
    simpa only [dif_pos hu, dif_pos hv] using
      (c.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) (SimpleGraph.induce_adj.mpr huv))
  have decreasing (n : ℕ) : valid (n + 1) ⊆ valid n := by
    intro c hc u v hu hv huv
    exact hc u v (by omega) (by omega) huv
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    valid decreasing inhabited (closed 0).isCompact closed
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro u v huv
  have hn := Set.mem_iInter.mp hc (max u v + 1)
  exact hn u v (by omega) (by omega) huv
