import OMAStatements.S_arxiv_2103_00102

open OMA.S_arxiv_2103_00102 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102.main := by
  intro X _ _ F V α hF hV hdisj hU hpos hone hlim hcont
  have hbound : ∀ n, ∀ y ∈ V n, |Real.log (α y)| ≤ logBound α (V n) := by
    intro n y hy
    have hc : IsCompact (V n) := (hV n).1.isClosed.isCompact
    have hco : ContinuousOn (fun x => |Real.log (α x)|) (V n) :=
      ((hcont n).log (fun x _ => (hpos x).ne')).abs
    have hb : BddAbove ((fun x => |Real.log (α x)|) '' V n) := hc.bddAbove_image hco
    exact le_csSup (bddAbove_insert.2 hb) (Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ F
  · rw [ContinuousAt, hone x hx, Metric.tendsto_nhds]
    intro ε hε
    have hexp : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
    rw [Metric.continuousAt_iff] at hexp
    obtain ⟨δ, hδ, hδε⟩ := hexp ε hε
    have hev := (Metric.tendsto_nhds.1 hlim) δ hδ
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hopen : IsOpen (⋃ n ∈ Finset.range N, V n)ᶜ :=
      (Set.Finite.isClosed_biUnion (Finset.finite_toSet _)
        (fun n _ => (hV n).1.isClosed)).isOpen_compl
    have hxU : x ∈ (⋃ n ∈ Finset.range N, V n)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, not_and]
      intro n _ hxn
      have : x ∈ Fᶜ := hU ▸ Set.mem_iUnion.2 ⟨n, hxn⟩
      exact this hx
    filter_upwards [hopen.mem_nhds hxU] with y hy
    by_cases hyF : y ∈ F
    · rw [hone y hyF, dist_self]; exact hε
    · have : y ∈ ⋃ n, V n := by rw [hU]; exact hyF
      obtain ⟨n, hyn⟩ := Set.mem_iUnion.1 this
      have hn : N ≤ n := by
        by_contra hlt
        push Not at hlt
        simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, not_and] at hy
        exact hy n (Finset.mem_range.2 hlt) hyn
      have h1 := hbound n y hyn
      have h2 := hN n hn
      rw [Real.dist_eq, sub_zero] at h2
      have h3 : dist (Real.log (α y)) 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        have h0 : 0 ≤ logBound α (V n) := le_trans (abs_nonneg _) h1
        rw [abs_of_nonneg h0] at h2
        linarith
      have := hδε h3
      rwa [Real.exp_log (hpos y), Real.exp_zero] at this
  · have : x ∈ ⋃ n, V n := by rw [hU]; exact hx
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 this
    exact (hcont n).continuousAt ((hV n).1.isOpen.mem_nhds hxn)
